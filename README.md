# Proving the Riemman Hypothesis in TypeScript

Requirements: all files in .ts, a single tsc call verifies that the Riemann Hypothesis is true

#Why

Sometimes a intrusive thought compels you do to something silly. The TypeScript compiler was not designed to prove theorems however it is Turing complete which means you can use it to do anything (including run [DOOM](https://github.com/MichiganTypeScript/typescript-types-only-wasm-runtime)).  Just because you can do something doesn't mean you should, this project is an example of something you should not do.  Probably. Most definitely no do. 

Tired of feeling like you can can't participate in Mathematics ? Know some Javascript and want to get in on that AI math proof action? Want to recklessly burn compute to do something tremendously inefficient ?  This project is for you!  Using nothing more than the TypeScript type system you can verify the proof of one of mathematics most seminal problems.

#Requirments

16gb of ram 
A lot of patience it will take several days depending on how many cores you have.

#How to run

```sh
git clone https://github.com/FrickHazard/typescript-riemann-hypothesis.git
cd typescript-riemann-hypothesis
npm install
npm run verify
```

`npm run verify` is made to finish on any machine with 16 GB of memory, however slowly: jobs
are counted with their full heap so they never outgrow memory, there are no timeouts, and a
unit that runs out of memory is split down to single declarations, which get a 12 GB heap
(alone, if that is all that fits). It is resumable: every verdict is saved as it comes in, so
stop it at any time and run it again to continue. Progress: `node tools/status.mjs proof`.

Project Break down:
1. Implement LEAN kernel in Typescript types (Calculus of Inductive Construction) [kernel](/src)
2. Add hook to a LEAN compiler to intercept base types received by LEAN kernel during Riemann hypothesis proof (including MathLib code)
3. Convert inductive type to ts file via export
4. Come up with DAG structure, and project splitting to not OOM tsc

Helpful resources:
* A repo that implements WASM in Typescript Types: https://github.com/MichiganTypeScript/typescript-types-only-wasm-runtime
* List and benchmark for LEAN kernels: https://github.com/leanprover/lean-kernel-arena
* The community REPO with clean up for LEAN proof: https://github.com/leanprover-community/riemann-hypothesis/tree/main
* LEAN MathLib : https://github.com/leanprover-community/mathlib4

## Development

```sh
npm install          # also patches TypeScript's instantiation limits (docs/scaling.md)
npm run check        # kernel tests + real Lean exports, ~3 min
npm run check:slow   # heavier exports, ~7 min
```

Lean exports: `tools/export-lean.sh Init Nat.add_comm` (see exports/README.md).

**Want to help make it faster?** See [CONTRIBUTING.md](CONTRIBUTING.md): setup, checking
parts of the proof, A/B timing and profiling, recipes, a map of the files, and open ideas.

## Progress (2026-11-25)

Lean kernel in TS types modeled on nano-lean (levels, whnf/defeq/infer, inductives with iota/K/structure eta, Nat literals; inductive blocks not yet validated) → `tools/lean2ts.mjs` converts lean4export exports → verified real Lean core and Mathlib lemmas and 30/32 nano-lean fixtures with one patched `tsc` (TypeScript 6.0.3) → built the riemann-hypothesis proof locally (59,828 modules, 11.4 h), ranked its 1.41M constants by dependency closure, and checked the 9,307 smallest as incremental `tsc -b` projects (`tools/batch.mjs`, persistent `tools/ExportServer.lean`) → replaced the single-session exporter with a resumable per-module one (`tools/ModExport.lean`, 77 GB in ~45 min) and a compact deterministic TS format (`tools/modts.mjs` v2: 64,290 files, 23.6 GB, 4.89 GB compressed) → switched to the new 806-file edition of the proof (git submodule `lean/riemann-hypothesis`): built locally in 74 min, 222,119 constants, whole closure committed as TypeScript in `proof/` (5,394 files, 1.43 GB, ~0.30 GB compressed).

**Smaller edition (2026-11-26).** `leanprover-community/riemann-hypothesis` `main` is now the 806-file readable edition of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Lean v4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, commit `d1a89786248472c61263785a6fe60d9fec66afc2`), same five theorems and axioms. Through the same pipeline (export tools rebuilt for v4.35.0):

| | old (59,869 files, `9282d3a1`) | new (806 files, `d1a89786`) |
|---|---|---|
| Lean build | 11.4 h | 74 min |
| Closure | 1,409,262 constants | 222,119 |
| Per-module export | ~45 min, 77 GB NDJSON | 2 min 15 s, 4.7 GB |
| TypeScript (format v2) | 64,290 files, 23.6 GB, 4.89 GB compressed | 5,394 files, 1.43 GB, 0.30 GB compressed |

In the new closure, the riemann-hypothesis modules are 64% of the NDJSON (803 modules, 3.0 GB) and Mathlib 15% (4,420 modules, 0.7 GB).

## Verification status (2026-11-26)

Live progress of the full run: **[PROGRESS.md](PROGRESS.md)** (verified declarations per part of the proof, remaining time estimate, kernel worklist), regenerated with `node tools/status.mjs proof --md PROGRESS.md`.

**The Riemann Hypothesis is not yet verified by `tsc`.** What exists today:

- `proof/` holds the whole proof closure as TypeScript (all 222,119 constants, 5,394 module files plus interface files `X.api.ts`, where theorems appear as statements only so each proof is checked once, in its own module).
- `tools/checkall.mjs` checks every module with `tsc` (via `tools/modcheck.mjs`), cheapest first, resumably. A first run verified **128 modules (3,301 declarations), all of Lean core's `Init.Prelude` and `Init.Core` among them, with 0 failures**, before it was stopped.
- The kernel is the bottleneck: declarations take 0.2 s to ~50 s each, so a full run would take days at this speed. Speeding up the kernel (caching whnf/defeq results, as nano-lean does) is the next step; the final claim should come from one full run on the final kernel.
- Kernel features: definitions, theorems (proof irrelevance), let, projections, Nat/String literals with GMP-style Nat reduction, Quot reduction, K-like and structure eta; inductive types validated as Lean does (single, mutual, nested; positivity, universe bounds, recursors regenerated and compared, rules included); the four `Quot` primitives accepted only with their builtin types, after `Eq` (`src/quot.d.ts`); the reserved names the kernel computes with (`Nat`, `Bool`, `String`, the accelerated `Nat` operations) only with their expected kinds, types and constructors, and `Nat.add`/`sub`/`mul`/`pow`/`beq`/`ble` only if their defining equations hold definitionally on free variables, so literal arithmetic agrees with unfolding (`src/prim.d.ts`; Lean and nano-lean trust these bodies by name, as we still do for `div`/`mod`/`gcd`).
- Module boundaries: each module's check also asserts its interface file (`X.api.ts`, what importers and pruned environments see) is exactly its declarations, theorems as statements (`ApiMatches`), and that its names are its own in the global name table `proof/names.d.ts`, which `tsc` checks free of duplicates (`OwnedBy`, `tools/names.mjs`): no module can redeclare a name another one declares.
- Input hardening (`src/wf.d.ts`): a declaration is checked only if every node is exactly a kernel constructor instance: no free locals (a local carries its own type, so one of type `P` would prove `P`; the previous kernel accepted that), no lying cached facts (loose-bvar range, has-local), no `never`/`any`/unions, literal names, canonical Nat literals, non-empty universe names. Each declaration is checked at its own position only (else it could see itself). Results are exact (`Verdict`): `never`, which `tsc` lets satisfy any constraint, is a failure.

### What a full run would mean (trusted base)

- **`tsc` 6.0.3** (only its depth/instantiation guards are lifted), and **our kernel** (`src/*.d.ts`, ~2,300 lines of types, after nano-lean). The kernel is declaration files so proof checks load it without re-checking it (that re-check cost ~47 s per `tsc` run); it is fully type-checked by the test suite and once per full run (`kernel.tsconfig.json`, checkall's `@kernel` unit), so no kernel type error (which could degrade to `any`) goes unnoticed.
- **The export pipeline** (lean4export, `lean2ts`, `modts`, `prune`): it is checked against itself only at module interfaces; a mistranslation would make us check a different proof. Pruned environments are copies (alpha-renamed) of interface entries made by `prune.mjs`; its selection can only drop declarations (fail-safe), but the copy is trusted. Which declarations each run checks is decided by the check files and `checkall` (all of them, module by module).
- **The statement.** `node tools/statement.mjs proof RiemannHypothesis --defs` prints it from the TypeScript the kernel checks: `Main.riemannHypothesis : RiemannHypothesis`, Mathlib's definition, i.e. ∀ s : ℂ, ζ(s) = 0 → ¬(∃ n : ℕ, s = −2(n+1)) → s ≠ 1 → Re s = 1/2 (with Mathlib's definitions of ζ, ℂ, ℝ, also checked).
- **Axioms:** the whole proof declares only `propext`, `Classical.choice` and `Quot.sound`.

Reproduce a module check: `node tools/modcheck.mjs proof Init.Core` (needs `npm install`).

**On a 16 GB PC** (the memory goal: every check unit fits one job with a 12 GB heap; it takes longer than with more cores): `node tools/checkall.mjs proof --prune --jobs 1 --heap 12000 --big-heap 12000 --timeout 7200`. Units that time out or run out of memory are bisected down to single declarations; on bigger machines run more `--jobs` with a smaller `--heap` and let the `--big-heap` slot (one at a time) retry the single declarations that need more. Peak memory per unit is recorded in the results (column 6, MB) and summarized in PROGRESS.md.

**The complete, unverified proof source is in git**: `proof/ts` (terms), `proof/ts/*.api.ts` (interfaces) and `proof/check` (one check file per module, asserting `Verified<...>` for every one of the 222,119 declarations). `proof/tsconfig.json` includes all 5,394 check files, so `tools/tsc.sh -p proof` is the single `tsc` call that would verify the whole proof; at today's kernel speed that is hypothetical (days of CPU, more memory than one process has), so the same checks are run module by module.

## Pipeline artifacts: NDJSON vs TypeScript

The proof passes through two encodings of the same content:

| | NDJSON (`../rh-ndjson/<Module>.ndjson`) | TypeScript (`../rh-ts/ts/<Module path>.ts`) |
|---|---|---|
| Produced by | `tools/ModExport.lean` reading the `.olean` files (Lean) | `tools/modts.mjs` from the NDJSON (Node) |
| What it is | Lean's kernel data (`Expr`, `ConstantInfo`) in lean4export format: one JSON object per line (a name, level, expression node or declaration), referring to earlier lines by number | the same terms as type aliases and `Thm<...>`/`Defn<...>` declarations, which `tsc` checks by evaluating them through the kernel in `src/` |
| Example node | `{"ie":8,"app":{"fn":7,"arg":2}}` | `export type H8f3a91c2d0e4b7a1 = App<H1c2d..., H7e9f...>;` |
| Node names | numbers, local to each module file | content hashes, identical everywhere |
| Extras | none | imports between modules, `Decls` tables; later, environments and check statements |
| Cost to regenerate | needs Lean and the ~33 GB environment (~45 min for the RH proof) | fast and parallel, from the NDJSON alone |
| Role | durable snapshot of the proof terms; keep it (compressed) | what `tsc` checks; regenerate whenever the layout changes |

So the expensive Lean step runs once, and every change to the TypeScript side (inlining single-use nodes, direct declaration references, global compression, project layout) is a cheap regeneration from the NDJSON. Both stages are deterministic and resumable: reruns skip modules whose output exists and is up to date.

For the RH proof (2026-11-25): 64,290 modules covering all 1,409,262 constants of the five target theorems' closure, 77 GB of NDJSON, exported in ~45 min with resumption (a restarted run skipped the 13,545 modules already done).

## The proof in this repo

- `lean/riemann-hypothesis/`: git submodule of [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis), pinned (shallow) to `d1a89786248472c61263785a6fe60d9fec66afc2`: the 806-file edition (Lean v4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`). `git submodule update --init --depth 1` fetches it.
- `proof/`: the whole proof closure of its five target theorems (222,119 constants) as TypeScript, generated by `tools/modts.mjs` (format v2) from that build: `proof/ts/<Module path>.ts`, one file per Lean module (5,394 files, 1.43 GB, ~0.30 GB compressed), and `proof/manifest.json` mapping each module to its file, declarations and the modules it references. Deterministic: regenerating from the same build gives identical files. Not yet part of `npm run check`: wiring per-module checking (constants referring directly to their declarations, `tsc -b` per module) is the next step.

- `lean/grh-lean/`: git submodule of [lsernau/grh-lean](https://github.com/lsernau/grh-lean), pinned (shallow) to `72fead102f663d5c7a407964a13dc0cf9d977207`: the source of the edition above (`grh/`, ~477k lines incl. comments) and the **compact edition** `grh-compact/` (796 files, ~113k lines; same five theorems, same Lean v4.35.0 and Mathlib). Not yet built or exported here; the recipe below applies with `lean/grh-lean/grh-compact` as the project.

## How the TypeScript is generated (compact)

1. **Lean build** of the proof; the kernel-checked terms live in the `.olean` files.
2. **Closure**: `tools/deps.lean` lists every constant the five target theorems depend on (types and proofs, transitively).
3. **Export** (`tools/ModExport.lean`, on lean4export): one NDJSON file per Lean module with that module's declarations; other modules' constants stay references by name. Per-module tables keep memory bounded; finished modules are skipped on rerun.
4. **Convert** (`tools/modts.mjs`): each NDJSON becomes `proof/ts/<Module>.ts`, a DAG of type aliases (`A<f,a>` = application, `L`/`P` = lambda/pi, `C<"name">` = constant, `B<i>` = bound variable, `S<level>` = sort) plus `Thm`/`Defn`/`Induct`/... declarations and an exported `Decls` table. Single-use nodes are inlined; names are file-local; output is deterministic. `manifest.json` maps module → file, declarations, imported modules.
5. **Proof-irrelevance workaround.** Lean's kernel never needs a theorem's proof after checking it, only its statement, but TypeScript has no notion of that: a program that imports a module keeps every type in it alive and evaluable. So each module also gets `X.api.ts`, where every theorem `Thm<name, params, type, proof>` is written as `Ax<name, params, type>` (an axiom with the same statement) and only the nodes the statements reach are kept (24% of the full size). Importers load only `.api.ts` files; each proof is checked once, in its own module's check. Sound because the axiom is exactly the statement just proved; incomplete only where checking would need to unfold a theorem's proof, which the Lean kernel avoids (theorems are opaque to reduction in practice). Same split as Lean's `.olean` / `.olean.private`.
6. **Check** (`proof/check/<Module>.check.ts`, generated by `tools/modcheck.mjs --no-run`; run by `tools/modcheck.mjs` and `tools/checkall.mjs`): per module, a check file merges its own `Decls` (each tagged with its position) with the imported interfaces and asserts `Verified<CheckDeclAt<Env, D, i>>` for each declaration: `tsc` evaluates the kernel on the types and fails with the kernel's error if a check fails. A declaration sees all imports and only earlier declarations of its module (no self- or forward references).

## Recipe: reproduce everything

### Current target: the 806-file edition (submodule)

Same tools as below; differences are the Lean version (v4.35.0) and paths. Times on the machine below.

```sh
git submodule update --init --depth 1
# lean4export and our export tools must be built with the proof's Lean version
cp -r ../lean4export ../lean4export-v435 && rm -rf ../lean4export-v435/.lake    # after step 1 below
echo "leanprover/lean4:v4.35.0" > ../lean4export-v435/lean-toolchain
(cd ../lean4export-v435 && lake build lean4export exportserver modexport)
# Mathlib cache (retry on transient network errors), then build: 74 min, 803 modules
(cd lean/riemann-hypothesis && MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 lake exe mathlib/cache get && lake build Main)
# Dependency graph (52 s, 222,119 constants), per-module export (2 min 15 s, 4.7 GB), TypeScript (2 min)
# tools/export-targets.txt: the five theorems, the permitted axioms and the kernel primitives
(cd lean/riemann-hypothesis && lake env lean --run ../../tools/deps.lean Main ../../../rh2-deps.tsv $(cat ../../tools/export-targets.txt))
cut -f1 ../rh2-deps.tsv > ../rh2-names.txt
(cd lean/riemann-hypothesis && lake env ../../../lean4export-v435/.lake/build/bin/modexport Main ../../../rh2-names.txt ../../../rh2-ndjson 0 1 11)
node --max-old-space-size=16000 tools/modts.mjs ../rh2-ndjson proof
# Heavy theorems (tools/split-targets.tsv: their check does not fit a 12 GB heap) re-exported
# with large sub-proofs as auxiliary theorems THM._split_<i>, then modts, names, apirefs (7 min).
# A theorem can also be given a replacement proof of the same statement (tools/alt, e.g. a
# `decide` over Nat for one over ZMod 80: 22 s / 4 GB instead of 535 s / 16 GB).
# Statements are unchanged and the kernel checks every piece: a wrong split can only fail.
cp tools/SplitExport.lean ../lean4export-v435/ && printf '\n[[lean_exe]]\nname = "splitexport"\nroot = "SplitExport"\n' >> ../lean4export-v435/lakefile.toml
(cd ../lean4export-v435 && lake build splitexport)
tools/split.sh ../rh2-ndjson proof lean/riemann-hypothesis ../lean4export-v435
```

### Original edition: 59,869 files (Lean v4.37.0-rc1)

Pins: Lean `v4.37.0-rc1`; [riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) `9282d3a102c4aff0e6026746db2a8990f5d9cddd`, which pins Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`; [lean4export](https://github.com/leanprover/lean4export) `df81913eee5519d5a88ae5b0fd701b5298cc29ab` (format 3.1.0); Node 26; `typescript@6.0.3`. Kernel design reference: [nano-lean](https://github.com/sdiehl/nano-lean) `5cd4a25`. All repos are siblings of this one. Times are for an i7-8700K (6 cores), 46 GB RAM, SATA SSD.

```sh
# 0. Tools: elan (Lean), then this repo's deps (installs and patches TypeScript)
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
npm install

# 1. Sources
git clone https://github.com/leanprover-community/riemann-hypothesis ../riemann-hypothesis
git -C ../riemann-hypothesis checkout 9282d3a102c4aff0e6026746db2a8990f5d9cddd
git clone https://github.com/leanprover/lean4export ../lean4export
git -C ../lean4export checkout df81913eee5519d5a88ae5b0fd701b5298cc29ab
echo "leanprover/lean4:v4.37.0-rc1" > ../lean4export/lean-toolchain     # must match the .olean files
cp tools/ExportServer.lean tools/ModExport.lean ../lean4export/
git -C ../lean4export apply ../typescript-riemann-hypothesis/tools/lean4export-exportOnly.patch   # per-module export filter
printf '\n[[lean_exe]]\nname = "exportserver"\nroot = "ExportServer"\n\n[[lean_exe]]\nname = "modexport"\nroot = "ModExport"\n' >> ../lean4export/lakefile.toml
(cd ../lean4export && lake build lean4export exportserver modexport)

# 2. Mathlib's official cache, then compile the proof ourselves (Lean's kernel checks it)
(cd ../riemann-hypothesis && MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 lake exe mathlib/cache get)  # 7.8 GB
(cd ../riemann-hypothesis && lake build Main)  # ~11.4 h, 59,828 modules, 223 GB (164 GB of it .setup.json, safe to delete)

# 3. Dependency graph of the five target theorems, ranked smallest closure first
(cd ../riemann-hypothesis && lake env lean --run ../typescript-riemann-hypothesis/tools/deps.lean \
  Main ../rh-deps.tsv $(cat export-targets.txt))                          # ~16 min, 1.41M constants, 2.6 GB
node --max-old-space-size=20000 tools/closure.mjs ../rh-deps.tsv 5000 --all > ../rh-order-all.tsv   # ~1 min

# 4a. Export the whole proof per Lean module (resumable: rerun to continue; N parallel workers),
#     then generate deterministic TypeScript per module plus manifest.json (resumable, parallel)
cut -f1 ../rh-deps.tsv > ../rh-names.txt
(cd ../riemann-hypothesis && lake env ../lean4export/.lake/build/bin/modexport Main ../rh-names.txt ../rh-ndjson 0 1 11)  # 11 threads
node tools/modts.mjs ../rh-ndjson ../rh-ts
# 4b. Or check incrementally, smallest first, one tsc -b project per batch
node --max-old-space-size=20000 tools/closure.mjs ../rh-deps.tsv 5000 > ../rh-order.tsv
node tools/batch.mjs init ../rh-ts ../rh-order.tsv
TSC_HEAP_MB=12000 node tools/batch.mjs run ../rh-ts --size 300 --count 40 --thm-as-axiom
```

### Existing servers and checkers for this proof

- **Mathlib cache**: `https://cache.mathlib.org/mathlib4` (official prebuilt Mathlib; used in step 2).
- **riemann-hypothesis cache**: `https://rh-cache.taucetiproject.org` (Cloudflare R2), fetched by `lake exe cache get` in that repo; replaces the 11 h build with a download. Its docs note it includes outputs from untrusted pull requests and volunteer machines; that cannot make our kernel accept a false proof (every exported declaration is re-checked), only make us check the wrong thing, so pin the revision. See its `verification/CACHE.md`.
- **Original published build**: [JackMcCarthy/riemann-hypothesis-build](https://huggingface.co/datasets/JackMcCarthy/riemann-hypothesis-build/tree/9036e64326acf4acfae159b96664e9708445c1d1) on Hugging Face (Lean 4.33.1 source).
- **Independent checks already run by that project**: `lake comparator` checks `Main` proves exactly the statements in `Challenge.lean` with only `propext`, `Quot.sound`, `Classical.choice`, and that Lean's kernel and [nanoda](https://github.com/ammkrn/nanoda_lib) accept it.

## To do once the full proof is checked: a committed check plan for plain `tsc -b`

Today `tools/checkall.mjs` decides at run time how to split the proof into tsc runs (ranges of a module's declarations, bisected when too heavy; bigger heap and cheap projections for single heavy declarations), and `tools/modcheck.mjs` generates each unit's check file and tsconfig under `proof/check/`. The export (`proof/ts/`) is not changed by checking (only by `tools/split.sh`, which re-exports a few heavy theorems as pieces: tools/split-targets.tsv). To let a user verify with `tsc -b` alone:

1. **Plan file** (TSV, committed): every unit as module, declaration range, heap, conversion strategy.
2. **Generated from the plan**: each unit's `.check.ts` + `tsconfig.json`, and a root `tsconfig.json` whose `references` list them all, so one `tsc -b` (patched TypeScript, large stack and heap via `tools/tsc.sh -b` or `NODE_OPTIONS`) checks everything. Units are independent: each checks its declarations against the unchanged module files.
3. **Initial plan from static size estimates** (module bytes, term DAG size, nested lets), **refined by measured cost**: a run records time and peak memory per unit, bisects what is too heavy, merges light neighbours (each tsc process pays a fixed environment-loading cost), and writes the result back to the plan. Size alone predicts cost badly (IsTensorClass.mk has a small type and needed 12 GB+; many large proofs check in seconds), so the committed plan is the measured one. Recalibrate when a kernel change shifts costs.
4. **Coverage checked by tsc itself**: a wrong split can only make checks slower or run out of memory, never make something false verify; the risk is a declaration in no unit, which would never be checked. A generated file should assert, for each module, that its declaration names are exactly the union of its units' ranges, so the user's `tsc -b` checks coverage too.
5. **To verify first**: that `tsc -b` frees each project's checker memory between projects (our runs use one process per unit; if memory builds up, fall back to a script running `tsc -p` per project), and how TypeScript 6 wants composite projects that only check (declaration-only output and `.tsbuildinfo`, which also makes an interrupted `tsc -b` resumable). `tools/lean2ts-split.mjs` (one export as a chain of `tsc -b` projects) is the earlier version of this idea.

## Future work: compressing proofs in the hook

Today the hook (`tools/lean2ts.mjs` and the project generators) is a faithful 1:1 transcription of the exported Lean proof terms. It should eventually rewrite them before emitting TypeScript, to meet two goals at once:

1. **Smaller TypeScript**: fewer bytes of `.ts`/`.d.ts` and fewer type aliases.
2. **Faster verification by `tsc`**: fewer and cheaper type instantiations for the kernel.

This optimization has to work across the whole proof, outside Lean module (and batch/project) boundaries, not one module at a time: the compression opportunities, such as subterms, instance chains or proof patterns repeated in declarations of many different modules, only show up globally. Candidate techniques: global hash-consing beyond what the export already shares; factoring repeated subterms into shared definitions, abstracted over their free variables and placed where all their users can import them; equivalent encodings that `tsc` evaluates faster (see `docs/scaling.md`); and pre-normalizing terms where that makes checking cheaper. The project layout would then follow the compressed DAG rather than export order.

Soundness constraint: the kernel still checks every rewritten declaration, and a rewrite is only allowed if the original statement follows from it by the kernel's own definitional unfolding, so compression can never change what is proved.

**Using compressors as a signal.** gzip/zstd can point at shared type structure, but not on the raw output: on generated RH projects, one project compresses 5-6.5x (gzip -9), yet three ~18 MB projects compress only 0.5% better together than separately even with a 128 MB window (`zstd --long=27`). The export is already a DAG, so identical subterms are shared once; what repeats across modules are near-identical terms that differ in a few children, and unique node ids hide them from a compressor. The signal comes from canonicalizing first: rewrite each child reference as a fingerprint of its subtree up to depth k (shape and constant names, not node ids), then measure compressibility or count repeated fingerprints, globally. Terms that agree down to depth k then look identical, so the ratio (and the most frequent fingerprints) estimate what abstracting over the differing parts could save, and where; varying k shows how deep the sharing goes. (Erasing references outright is not a usable signal: it makes every line one of a few shapes and compresses ~200x trivially.)

**Pairwise compression: finding which modules share structure.** Compressing *pairs* of files turns a compressor into a similarity measure between them. For files x and y with compressed sizes C(x), C(y) and C(xy) (the two concatenated), the shared information is roughly C(x) + C(y) - C(xy), and the normalized compression distance

    NCD(x, y) = (C(xy) - min(C(x), C(y))) / max(C(x), C(y))

is near 0 when y adds little to x (shared structure) and near 1 when they are unrelated. Plan:

1. **Canonicalize** each module's (or project's) terms as above, so that structurally equal subterms are textually equal regardless of node ids (fingerprints to depth k).
2. **Compute pairwise NCD** with a long-window compressor (`zstd --long`, so matches across the whole pair are seen). All pairs of ~70k modules is too many, so: compute fingerprint sets per module, use MinHash/LSH to find candidate pairs with overlapping fingerprints, and only compress those pairs. Our measurement so far (0.5% gain for 3 adjacent export groups, uncanonicalized) is the baseline this must beat.
3. **Build a similarity graph** (modules as nodes, shared size as edge weight) and use it to (a) find subterm patterns shared by many modules, which become shared definitions abstracted over their differing parts, placed in a project every user can import; and (b) group modules that share a lot into the same `tsc -b` project, so the shared types are created once per program.
4. **Validate** each extraction by the two goals: total `.ts` size goes down and `tsc` check time goes down. Compression ratios only point at candidates; the kernel check time is the real measure.
