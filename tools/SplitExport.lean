/-
Re-export one module with some of its theorems split into auxiliary theorems, for
declarations too heavy for one tsc process.

  lake env lean --run SplitExport.lean MODULE NAMES.txt OUT.ndjson MIN_NODES THEOREM...

(run from the proof's Lean project, with lean4export's build on LEAN_PATH; NAMES.txt is the
module's declarations in the original export, one per line). Each THEOREM's
proof is rewritten bottom-up: every proof argument of an application (also under binders)
that has at least MIN_NODES nodes (DAG size, after its own splitting) becomes an auxiliary
theorem `THEOREM._split_<i>` whose statement is that sub-proof's type, closed over the local
variables it uses (Lean's own `mkValueTypeClosure`, as for `_proof_<i>` lemmas), and the
sub-proof is replaced by that theorem applied to those variables. The output is the module's
export (as ModExport writes it) with the auxiliary theorems added before THEOREM and
THEOREM's value replaced.

Soundness does not depend on this tool: THEOREM's statement and every other declaration are
unchanged, the auxiliary theorems are new declarations the kernel checks like any other,
and THEOREM's new proof is checked against its unchanged statement. A wrong split can only
make a check fail. (By proof irrelevance any proof of a proposition serves; Lean adds the
auxiliary theorems with its own kernel here too, as it does for `_proof_<i>`.)
-/
import Export
import Std.Data.HashSet
open Lean Meta

/-- Number of distinct subterms (sharing counted once). -/
def dagSize (e : Expr) : Nat := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut todo := #[e]
  let mut n := 0
  while h : todo.size > 0 do
    let x := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains x then continue
    seen := seen.insert x
    n := n + 1
    match x with
    | .app f a => todo := todo.push f |>.push a
    | .lam _ t b _ | .forallE _ t b _ => todo := todo.push t |>.push b
    | .letE _ t v b _ => todo := todo.push t |>.push v |>.push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return n

structure SplitState where
  next : Nat := 0
  made : Array Name := #[]
  /-- results per subterm (with its free locals, which are unique), so a shared subterm
  is visited once: the proof is a DAG, much smaller than its tree -/
  done : Std.HashMap Expr Expr := {}
  /-- DAG sizes of results, same reason -/
  size : Std.HashMap Expr Nat := {}

/-- DAG size, memoized across calls (an approximation: sharing between siblings is
counted twice, which only makes a cut come earlier). -/
partial def sizeOf' (e : Expr) : StateRefT SplitState MetaM Nat := do
  if let some n := (← get).size[e]? then return n
  let n ← match e with
    | .app f a => pure (1 + (← sizeOf' f) + (← sizeOf' a))
    | .lam _ t b _ | .forallE _ t b _ => pure (1 + (← sizeOf' t) + (← sizeOf' b))
    | .letE _ t v b _ => pure (1 + (← sizeOf' t) + (← sizeOf' v) + (← sizeOf' b))
    | .mdata _ b | .proj _ _ b => pure (1 + (← sizeOf' b))
    | _ => pure 1
  modify fun s => { s with size := s.size.insert e n }
  return n

/-- The sub-proof `a` as a new auxiliary theorem, applied to the locals it uses; `a` itself
if Lean's kernel rejects that theorem (the closure can miss a dependency, e.g. a local whose
type mentions a let-bound one), which only means one cut less. -/
def liftProof (base : Name) (a : Expr) : StateRefT SplitState MetaM Expr := do
  let s ← get
  let name := base ++ Name.mkSimple s!"_split_{s.next}"
  try
    let ty ← instantiateMVars (← inferType a)
    -- let-bound locals (the proof's own `let`s) are inlined, so every auxiliary theorem and its
    -- caller agree on them (as parameters, an inner theorem's statement would not match)
    let r ← Closure.mkValueTypeClosure ty a (zetaDelta := true)
    addDecl (.thmDecl { name, levelParams := r.levelParams.toList, type := r.type, value := r.value })
    set { s with next := s.next + 1, made := s.made.push name }
    return mkAppN (mkConst name r.levelArgs.toList) r.exprArgs
  catch e =>
    IO.eprintln s!"  kept inline (rejected as {name}, {← sizeOf' a} nodes): {(← e.toMessageData.toString).take 300}"
    set { s with next := s.next + 1 }
    return a

partial def splitProof (base : Name) (minNodes : Nat) (e : Expr) : StateRefT SplitState MetaM Expr := do
  if let some r := (← get).done[e]? then return r
  let r ← match e with
    | .lam .. => lambdaTelescope e fun xs b => do mkLambdaFVars xs (← splitProof base minNodes b)
    | .letE n t v b nd =>
      let v ← splitProof base minNodes v
      -- generalizeNondepLet := false: by default a nondependent let (`have x := v; b`) comes
      -- back as `fun x => b`, a proof of a different statement
      withLetDecl n t v (nondep := nd) fun x => do
        mkLetFVars #[x] (← splitProof base minNodes (b.instantiate1 x)) (generalizeNondepLet := false)
    | .mdata _ b => splitProof base minNodes b
    | .proj s i b => pure (.proj s i (← splitProof base minNodes b))
    | .app .. =>
      let f := e.getAppFn
      let mut args := e.getAppArgs
      for i in [:args.size] do
        let a ← splitProof base minNodes args[i]!
        args := args.set! i (← if (← sizeOf' a) ≥ minNodes && (← isProof a) then liftProof base a else pure a)
      pure (mkAppN f args)
    | _ => pure e
  modify fun s => { s with done := s.done.insert e r }
  return r

def runMeta (env : Environment) (x : MetaM α) : IO (α × Environment) := do
  let ctx : Core.Context := { fileName := "<split>", fileMap := default, maxHeartbeats := 0 }
  let (a, st) ← (x.run' {} {}).toIO ctx { env }
  return (a, st.env)

def main (args : List String) : IO Unit := do
  -- --import MOD (repeatable): modules with replacement proofs (tools/alt)
  let rec imports : List String → List String × List String
    | "--import" :: m :: rest => let (i, r) := imports rest; (m :: i, r)
    | a :: rest => let (i, r) := imports rest; (i, a :: r)
    | [] => ([], [])
  let (extra, args) := imports args
  let mod :: namesPath :: out :: minS :: thms := args
    | throw <| IO.userError "usage: SplitExport MODULE NAMES.txt OUT.ndjson MIN_NODES [--import ALTMODULE]... THEOREM|THEOREM=REPLACEMENT..."
  let some minNodes := minS.toNat? | throw <| IO.userError "bad MIN_NODES"
  initSearchPath (← findSysroot)
  let nameOf (m : String) : Name := Syntax.decodeNameLit ("`" ++ m) |>.get!
  let modName := nameOf mod
  let env ← importModules (#[{ module := modName }] ++ (extra.map fun m => { module := nameOf m }).toArray) {}
  let extraIdx := extra.filterMap (env.getModuleIdx? <| nameOf ·)
  let some modIdx := env.getModuleIdx? modName | throw <| IO.userError s!"module {mod} not loaded"
  let table : Std.HashMap String Name := env.constants.toList.foldl (fun t (n, _) => t.insert n.toString n) {}
  -- the module's exported constants: exactly those of its original export (NAMES.txt, e.g.
  -- the manifest's `decls`), not recomputed: a constant Lean realizes on demand (a
  -- `congr_simp` lemma) belongs to whichever module realized it first, which depends on
  -- what is imported (ModExport imports the whole proof, this only the module)
  let mut own : NameSet := {}
  for line in (← IO.FS.lines namesPath) do
    if line.isEmpty then continue
    let some n := table[line]? | throw <| IO.userError s!"{line} not found"
    own := own.insert n
  let mut env := env
  let mut replaced : NameMap TheoremVal := {}
  let mut aux : NameSet := {}
  -- THEOREM=REPLACEMENT: THEOREM's proof becomes the theorem REPLACEMENT (same statement, a
  -- proof cheap for the TypeScript kernel, from an --import module); it and the constants Lean
  -- made for it there (its _proof/_simp lemmas) are exported with THEOREM's module
  for t in thms.filter (·.contains '=') do
    let [tn, rn] := t.splitOn "=" | throw <| IO.userError s!"bad replacement {t}"
    let some n := table[tn]? | throw <| IO.userError s!"theorem {tn} not found"
    let some (.thmInfo val) := env.find? n | throw <| IO.userError s!"{tn} is not a theorem"
    let some (.thmInfo rv) := env.find? (nameOf rn) | throw <| IO.userError s!"replacement {rn} is not a theorem"
    if rv.levelParams.length != val.levelParams.length then throw <| IO.userError s!"{rn}: universe parameters differ from {tn}'s"
    replaced := replaced.insert n { val with value := mkConst rv.name (val.levelParams.map Level.param) }
    IO.eprintln s!"{tn}: proof replaced by {rn} ({dagSize val.value} -> {dagSize rv.value} nodes)"
  for (c, _) in env.constants.toList do
    if let some i := env.getModuleIdxFor? c then
      if extraIdx.contains i then aux := aux.insert c
  for t in thms.filter (!·.contains '=') do
    let some n := table[t]? | throw <| IO.userError s!"theorem {t} not found"
    let some (.thmInfo val) := env.find? n | throw <| IO.userError s!"{t} is not a theorem"
    let ((v, s), env') ← runMeta env ((splitProof n minNodes val.value).run {})
    -- the new proof itself, by Lean's kernel too (under a scratch name, not exported): the
    -- auxiliary theorems were each checked when added, the proof that uses them was not
    let chk : Declaration := .thmDecl { val with name := n ++ `_split_check, value := v, all := [n ++ `_split_check] }
    let (err, _) ← runMeta env' do
      try addDecl chk; pure none catch e => pure (some (← e.toMessageData.toString))
    if let some e := err then
      IO.eprintln s!"{t}: NOT SPLIT, Lean's kernel rejects the split proof: {e.take (if (← IO.getEnv "SPLIT_DEBUG").isSome then 20000 else 300)}"
      continue
    env := env'
    replaced := replaced.insert n { val with value := v }
    for a in s.made do aux := aux.insert a
    IO.eprintln s!"{t}: {dagSize val.value} nodes -> {dagSize v} nodes and {s.made.size} auxiliary theorems (split proof accepted by Lean's kernel)"
    for a in s.made do
      if let some (.thmInfo av) := env.find? a then
        IO.eprintln s!"  {a}: type {dagSize av.type}, value {dagSize av.value} nodes"
  let only := aux.foldl (·.insert ·) own
  let h ← IO.FS.Handle.mk out .write
  let old ← IO.setStdout (IO.FS.Stream.ofHandle h)
  try
    M.run env do
      let _ ← initState env []
      modify fun st => { st with exportOnly := some only }
      dumpMetadata
      -- the split theorems first (their auxiliary theorems and other dependencies before
      -- them), so no other constant pulls in the original
      -- Every split theorem is marked written up front, so no constant pulls in its original
      -- proof; so each one must be written before anything that depends on it, also through
      -- constants in between (GoodPairs: one split theorem uses mulClassOp, which uses the
      -- other). Before a split theorem, the split theorems its proof reaches are written first.
      let usedOf (ci : ConstantInfo) : Array Name := Id.run do
        let mut xs := ci.type.getUsedConstants
        if let some v := ci.value? (allowOpaque := true) then xs := xs ++ v.getUsedConstants
        if let .inductInfo iv := ci then
          for k in iv.ctors do
            if let some kc := env.find? k then xs := xs ++ kc.type.getUsedConstants
        return xs
      let depsOf (c : Name) : Array Name :=
        match replaced.find? c with
        | some v => v.type.getUsedConstants ++ v.value.getUsedConstants
        | none => (env.find? c).map usedOf |>.getD #[]
      -- the split theorems reachable from c through constants of this export (not through
      -- other split theorems, which handle their own)
      let reach (c : Name) : NameSet := Id.run do
        let mut seen : NameSet := {}
        let mut out : NameSet := {}
        let mut todo := depsOf c
        while h : todo.size > 0 do
          let d := todo[todo.size - 1]
          todo := todo.pop
          if seen.contains d || !only.contains d then continue
          seen := seen.insert d
          if replaced.contains d then out := out.insert d
          else todo := todo ++ depsOf d
        return out
      let mut order : Array (Name × TheoremVal) := #[]
      let mut placed : NameSet := {}
      let mut pending := replaced.toList.map (·.1)
      while !pending.isEmpty do
        let ready := pending.filter fun c => (reach c).toList.all fun d => d == c || placed.contains d
        if ready.isEmpty then throw <| IO.userError "split theorems depend on each other cyclically"
        for c in ready do
          order := order.push (c, (replaced.find? c).get!)
          placed := placed.insert c
        pending := pending.filter fun c => !ready.contains c
      for (c, _) in order do
        modify fun st => { st with visitedConstants := st.visitedConstants.insert c }
      for (c, val) in order do
        modify fun st => { st with noMDataExprs := {} }
        for d in val.type.getUsedConstants ++ val.value.getUsedConstants do dumpConstant d
        let obj := Json.mkObj [("thm", Json.mkObj [
          ("name", ← dumpName val.name),
          ("levelParams", ← dumpUparams val.levelParams),
          ("type", ← dumpExpr val.type),
          ("value", ← dumpExpr val.value),
          ("all", ← dumpNames val.all)])]
        IO.println obj.compress
      for c in own.toList do
        modify fun st => { st with noMDataExprs := {} }
        dumpConstant c
  finally
    let _ ← IO.setStdout old
  h.flush
