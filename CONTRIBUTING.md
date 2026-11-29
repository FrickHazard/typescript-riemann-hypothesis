# Contributing: making the kernel faster

The goal: `tsc` alone verifies the whole Riemann Hypothesis proof (222,121 Lean
declarations, exported to TypeScript in `proof/`) in about a day on one machine, with every
check unit fitting a 16 GB PC (one `tsc` with a 12 GB heap). The kernel is a Lean kernel
written in TypeScript types (`src/*.d.ts`). TypeScript 6.0.3 is patched only to lift its
instantiation and depth limits (`tools/patch-typescript.mjs`, [docs/scaling.md](docs/scaling.md)). Nothing
else in `tsc` may change, so all speed has to come from how the kernel is written (and,
later, from how the proof is exported).

Where it stands: [PROGRESS.md](PROGRESS.md). On 2026-11-28 the current kernel
(`k380dfcf2baba`) had verified 17.5% of the declarations in 53.5 core-hours, with no
declaration rejected. At about 4 s per declaration (8.5 s in the Riemann Hypothesis part),
the rest needs about 260 core-hours. That is too slow: we want 5-10x.

## Setup

```sh
git clone https://github.com/FrickHazard/typescript-riemann-hypothesis.git   # proof/ is ~1.7 GB
cd typescript-riemann-hypothesis
npm install            # installs TypeScript 6.0.3 and patches its limits
npm run check          # kernel tests (incl. rejection tests) + real Lean exports, ~3 min
node --max-old-space-size=8000 tools/apirefs.mjs proof   # reference table for --prune (generated, not in git)
cp results/results.k*.tsv proof/   # earlier kernels' per-unit timings (work order, baselines)
ulimit -s unlimited    # the kernel recurses deeply; tools also pass --stack-size
```

A recent Node (we use Node 26). No Lean is needed: the proof is already exported in `proof/ts`.

## Checking parts of the proof

One module (or a range of its declarations), the way the full run does it:

```sh
node tools/modcheck.mjs proof Mathlib.RingTheory.Flat.Equalizer --range 30:35 --prune
```

`--range A:B` checks declarations A..B-1 (each against everything before it). `--prune`
loads only the environment that range can reach. `--no-run` only writes the
`proof/check/.../tsconfig.*.json` so you can run tsc on it yourself:

```sh
node --stack-size=262144 --max-semi-space-size=64 --max-old-space-size=5000 \
  node_modules/typescript/lib/_tsc.js -p proof/check/Mathlib/RingTheory/Flat/tsconfig.Mathlib.RingTheory.Flat.Equalizer.r30-35.pruned.json
```

Exit 0 with no output means every declaration in the range was verified.

The whole proof, resumably, in parallel, within a memory budget: `npm run verify` picks jobs
and a budget from the machine's cores and RAM (and generates `apirefs.tsv` if missing);
arguments after `--` override its defaults. The same run spelled out (the numbers are what
a 46 GB box with 12 cores runs with, under a 30 GB budget):

```sh
node tools/checkall.mjs proof --jobs 10 --mem-budget 28000 --start-mb 2500 --heap 5000 \
  --big-heap 12000 --timeout 900 --single-timeout 3600 --chunk 20 --light-chunk 60 \
  --light-mb 3500 --prune
node tools/status.mjs proof        # progress summary (--md PROGRESS.md for the page)
```

Results go to `proof/results.k<kernel hash>.tsv` (one row per unit: key, status, seconds,
declarations, error, peak MB, heap). The kernel hash is `git rev-parse --short=12 HEAD:src`,
so any change to `src/` starts a fresh set of verdicts. Earlier results only decide the
order (earlier failures, then never-checked units, then the rest, longest first) and where
to pre-split heavy ranges. Units that crash or time out are split automatically, down to
single declarations, which get one retry with the 12 GB heap.

## Measuring a kernel change

Always compare against the same unit on the unchanged kernel, alternating runs, because
timings drift with machine load:

```sh
git worktree add ../kB && (cd ../kB && npm install)   # edit ../kB/src
tools/ab.sh . ../kB Mathlib.RingTheory.Flat.Equalizer 30:35 3
```

Good benchmark units (from `results/results.k380dfcf2baba.tsv`): pick some typical ones
(20-60 s), some heavy ones (`Mathlib.RingTheory.Flat.Equalizer` 35:37 takes 170 s and 4.7 GB),
and some from the Riemann Hypothesis part (`Lib.*`, `New.*`, `Main.*`). A change that wins
on one kind often loses on another, so test across kinds. After a change, `npm run check`
must still pass. It includes tests that the kernel *rejects* bad proofs and forged terms.

## Profiling

- **Which kernel functions cost the time:** `node tools/proftsc.mjs` writes
  `node_modules/typescript/lib/_tsc.prof.js`, a copy of tsc that times every
  conditional-type instantiation by the type alias it belongs to:
  ```sh
  TS_PROF_OUT=/tmp/p node --stack-size=262144 --max-old-space-size=5000 \
    node_modules/typescript/lib/_tsc.prof.js -p proof/check/.../tsconfig.X.pruned.json
  head -30 /tmp/p     # self seconds, share, cache misses, alias name
  ```
  `TS_PROF_LIVE=30` also dumps `/tmp/p.live` every 30 s, which helps for runs that crash.
- **Which tsc internals:** `node --cpu-prof --cpu-prof-interval 2000 ... _tsc.js -p ...`.
  Heavy units write profiles over 512 MB; summarize them with a streaming parser instead of
  `JSON.parse`.

## What we know so far

How tsc behaves with this kernel (details in `docs/scaling.md` and in the comments in `src/`):

- Every kernel function (`Whnf`, `Defeq`, `Infer`, ...) is a type alias, and tsc caches each
  instantiation by *all* its type arguments. Lean's kernel caches by term. Any extra argument
  that varies, such as the fresh-variable counter `N` or per-declaration state `S`, fragments
  the cache. `N` is now derived from the term's own local range (`NFor`, the `m` field on
  every node); `S` is still per declaration.
- Types that tsc flags as "possibly generic" get re-instantiated over and over. Sources we
  found and removed: deferred tuple-literal references in the generated proof files, object
  patterns with `infer` (use indexed access, `G<E, K>`), and mapped-type intersections.
- Memory: resolving a tuple's members (on `T["length"]`, `T[N]`, `T extends unknown[]`)
  also instantiates its base type `Array<E1 | E2 | ...>` with all of the lib's array methods,
  once for every distinct tuple of terms. Every check therefore runs with `noLib` and the
  kernel's own `src/lib.d.ts` (arrays with only `length` and an index signature). That cut
  the live heap by 30% (MinorBasis 50:55: 3.04 to 2.12 GB after full GC; `node --trace-gc`).
  In heap profiles (`node --heap-prof`), look for `instantiateSymbol` /
  `createInstantiatedSymbolTable`: those are object and tuple members being materialized.
- `clearActiveMapperCaches` (~9% of CPU on typical units): tsc clears every active mapper
  cache each time it fixes an inferred type, so `X extends infer V ? ... : ...` used only to
  bind a value costs more than a helper alias taking V as a type parameter. `R`, `Mm`, `NFor`
  and the `Whnf` loop use helpers now (5-12% faster). Many more such bindings remain
  (`grep -c "extends infer" src/*.d.ts`); a helper's argument is evaluated eagerly, so a
  binding that sits behind a branch must stay behind it.
- Which aliases pay for that walk: count it per alias with a measuring copy of tsc (wrap
  `getConditionalFlowTypeOfType`, attribute the steps to the enclosing statement's name).
- Which `infer`s pay most: the cost of a fix is the number of active mapper levels it clears
  (often ~80 deep, since alias arguments are evaluated eagerly and nest), so count fixes per
  alias *weighted by that depth* (wrap the `clearActiveMapperCaches()` call in
  `getInferredType`, attribute to the type parameter's declaring alias). On MinorBasis 50:55
  the three `infer`s of `InstMany`'s bound-variable case were half of the total; with them,
  the recursor (`ReduceIndRec`/`ApplyRule`), `ArgsEq`, the defeq loop, `DeclOf` and `WF`
  bound through helpers, the total fell from ~55M to ~12M cleared levels and
  DenseComplexPoints 20:26 from ~180 to ~125 s. Arithmetic on small values (two Nats, one
  recursor) belongs in aliases keyed by those values only (`Minus`, `RecPre`): tsc caches
  them per value, so their `infer` runs once per pair, not once per term.
  On FibreMeasure `InferAppP` had 8.6M of the steps (its per-argument recursion sat seven
  true branches deep); flattened into helper aliases, ~4-6% faster. On DenseComplexPoints
  the count led with `DeltaHint`, `Unfold`, `InstManyK`, `ReduceNat`; flattening the first,
  second and fourth gave another ~15% (both A/B orders); then `InstManyK`'s bvar case, `Same`, `ReduceRec` another 6-14%; then `WhnfCoreAppN`, `WhnfCoreK`'s projection, `ReduceProj`, `MkApps` 2-20%. Left:
  `SameK`, `LazyDelta`, `LazyDeltaStep`, `Head`, `Beta`.
- A/B order matters on a loaded machine: alternate which checkout runs first (`ab.sh B A`).
- `getConditionalFlowTypeOfType` walks all enclosing conditional types without caching, so
  deeply nested conditionals cost superlinear time. Split big conditionals into separate
  aliases (see `CheckRec*` in `src/inductive.d.ts`).
- Memory adds up across a unit's declarations (tsc never frees an instantiation). Two heavy
  declarations that each pass alone can run out of memory together.

Where the time goes now, on a heavy tensor-product unit (CPU profile, 2 declarations,
170 s):

| Cost | Share |
|---|---|
| garbage collection | 26% |
| building intersections/unions, mostly from `K & keyof E` in the field accessor `G` | ~9% |
| conditional-type instantiation and alias bookkeeping | ~18% |

By kernel alias (alias profiler, same unit):

| Alias | Share |
|---|---|
| `Mm` / `R` (local and bound-variable ranges kept on every node) | ~31% |
| `InstMany` | 14% |
| `SubstLevelsK` (universe substitution) | 9% |
| `Inst` | 5% |

On typical units, `DeclOf` (looking up environment entries) is about a quarter of the time,
and every unit pays about 5 s of fixed cost for loading its environment.

Tried and measured, no gain or worse (please don't repeat without a new angle):
- `ClosedAbove` keyed by the range (`ClosedR<R<E>, D>` at the call sites) instead of the node:
  MinorBasis 50:55 +1.5% instantiations, +6% memory, same time (the extra `R<E>` lookup per
  call costs more than the per-node conditional it saves).
- `InferK`'s const/sort/proj branches, `InferConst`, `InferLam`, `InferPi`, `SortLevel` and
  `IsProp` through helper aliases: MinorBasis 50:55 slightly slower (52/54 -> 54/55 s), light
  units mixed. Inference is ~5% of the time; its `infer`s are few and shallow.
- `G` as a conditional (`K extends keyof E ? E[K] : never`): 43% slower on heavy units.
- `R`/`Mm` reading the field again instead of `infer Q` (`G<X,"m"> extends Nat ? G<X,"m"> : null`): 13-40% slower on `MinorBasis` 50:55 (3 rounds); `infer` binds once, the repeats re-instantiate.
- Helper aliases instead of `infer` in `DeclOf`, `Unfold`, `ReduceProj`, `WhnfCoreK`'s projection and app branches (a third batch after `R`/`Mm`/`NFor`/`Whnf`): neutral on FibreMeasure and MinorBasis, 6% slower on DenseComplexPoints 20:26 (more alias layers than bindings saved).
- Sharing reduction caches across the declarations of a unit (timing test: `limit` dropped from `S`, unsound as such): no gain on FibreMeasure (19.4 vs 19.6 s) or MinorBasis 50:55 (134 vs 139 s). Declarations share little whnf/defeq work, so per-declaration `S` costs nothing measurable.
- Flattening `ReduceIndRec` and `ApplyRule` (recursor reduction) into helper aliases: MinorBasis 50:55 ~10% faster (75/67 -> 62/65 s), DenseComplexPoints 20:26 ~5% slower over 4 runs per side (avg 199 -> 210 s). Mixed, not deployed.
- Flattening `LazyDelta` and `Continue`: neutral (DenseComplexPoints 207/195 -> 207/198 s, MinorBasis 79/84 -> 79/72 s).
- Inlining `ClosedAbove` into `Inst`/`InstMany` (`[D] extends [[...R<E>, ...0[]]]` instead of `IsTrue<ClosedAbove<E, D>>`): slightly slower (DenseComplexPoints 233/223 -> 256/220 s, MinorBasis 79/78 -> 89/83 s).
- Table dispatch for `InferK`; app-first dispatch order.
- Lazy environment values (`() => V`).
- Dropping the `number extends Q["length"]` guard in `Mm`: no measurable change.

Open ideas, roughly by expected payoff:

1. **Less memory and garbage per node.** Memory sets how many checks fit in parallel, and
   GC is a quarter of the time. Cheaper node shapes, fewer intermediate types per reduction
   step, and avoiding re-creating `r`/`m` would all help.
2. **Sharing across declarations.** Branch `shared-state` (not yet reviewed or deployed)
   lets declarations that don't depend on per-declaration state share cached results
   (`SFor`, `Shareable` in `src/check.d.ts`). Measure it and review it for soundness.
3. **Cheaper unfolding of heavy `rfl`-style proofs.** Some declarations (for example
   `LinearMap.lTensor_tensor`, `Algebra.Generators.repr_CotangentSpaceMap`) need millions of
   reduction steps. The strategy matches Lean's (lazy delta reduction by definitional
   height), so the gains are in the per-step cost, or in caching whnf/defeq results by term
   where tsc's own caching misses.
4. **Exporter-side compression** (README, "Future work"): rewrite the exported terms so
   there is less for tsc to do, with the kernel still checking every rewritten declaration.

Soundness comes first. A change must not let the kernel accept anything Lean's kernel would
reject. Keep the rejection tests passing, and add one for any new shortcut.
`node tools/negtest.mjs MODULE` is a probe on real proof data: it pairs each theorem's
statement with another theorem's proof, and every pair must be rejected.

## Recipes

**Try a kernel change.**

```sh
git worktree add ../kB && (cd ../kB && npm install)   # edit ../kB/src/*.d.ts
(cd ../kB && npm run check)                           # tests, including rejection tests
tools/ab.sh . ../kB Mathlib.RingTheory.Flat.Equalizer 30:35 3      # typical
HEAP=6000 tools/ab.sh . ../kB Mathlib.RingTheory.Flat.Equalizer 35:37 2   # heavy
tools/bench.sh quick                                  # fixed benchmark declarations (run in each checkout)
```

**Find slow or heavy units in earlier results.** Columns: key, status, seconds,
declarations, error, peak MB, heap.

```sh
sort -t$'\t' -k3 -rn results/results.k380dfcf2baba.tsv | head -20   # slowest
sort -t$'\t' -k6 -rn results/results.k380dfcf2baba.tsv | head -20   # most memory
awk -F'\t' '$2!="OK"' results/results.k380dfcf2baba.tsv             # crashes / timeouts
awk -F'\t' '$1 ~ /^(Lib|New|Main)\./' results/results.k380dfcf2baba.tsv | sort -t$'\t' -k3 -rn | head   # RH part
```

**Look at one declaration.** A key `MODULE#A-B` means declarations A..B-1 of MODULE.

```sh
node tools/modcheck.mjs proof Lib.GLn.SchurModule.MinorBasis --range 48:49 --prune --no-run
grep 'C48 =' proof/check/Lib/GLn/SchurModule/MinorBasis.r48-49.pruned.check.ts   # its Lean name
node tools/statement.mjs proof NAME            # readable Lean-like statement (--defs: bodies too)
node tools/checkall.mjs proof --plan Lib.GLn.SchurModule.MinorBasis   # how checkall would split it
```

**Profile it.**

```sh
node tools/proftsc.mjs                          # once per npm install
TS_PROF_OUT=/tmp/p TS_PROF_LIVE=30 node --stack-size=262144 --max-old-space-size=12000 \
  node_modules/typescript/lib/_tsc.prof.js -p proof/check/Lib/GLn/SchurModule/tsconfig.Lib.GLn.SchurModule.MinorBasis.r48-49.pruned.json
head -30 /tmp/p.live; head -30 /tmp/p           # by kernel alias (live dump, then final)
node --cpu-prof --cpu-prof-dir=/tmp/cpu --cpu-prof-interval 2000 --stack-size=262144 \
  --max-old-space-size=12000 node_modules/typescript/lib/_tsc.js -p ...   # by tsc function
```

**Probe soundness on real data.**

```sh
node tools/negtest.mjs Mathlib.Logic.Relation 50          # wrong proofs: every pair must be rejected
node tools/negtest.mjs Mathlib.Logic.Relation 50 --self   # control: right proofs, all accepted
```

**Run the whole proof (or keep it running).** See "Checking parts of the proof" above. It is
resumable: rerun the same command after a stop and it continues. To lend or reclaim memory
while it runs, pass `--budget-file F` and write a number of MB into F. Generated check files
(`proof/check/**/*.r*`, `*.pruned*`, `*.env.ts`) and `proof/results*.tsv` are git-ignored.

## Files

The kernel (`src/`, TypeScript types only; each file follows a part of nano-lean's Rust
checker, see the comment at its top):

| File | What it is |
|---|---|
| `src/expr.d.ts` | terms: de Bruijn bound variables, locals, constants, app/lam/pi/let, projections, literals; cached ranges `r` (loose bound variables) and `m` (locals) on every node; field access `G` |
| `src/level.d.ts` | universe levels, substitution, a complete decision procedure for `<=` and `=` |
| `src/lib.d.ts` | the global lib for every check (configs set `noLib`): arrays, `Exclude`, `Record` and the interfaces tsc requires |
| `src/whnf.d.ts` | weak head normalization: beta, delta (unfolding), iota (recursors), projections, Nat literal arithmetic, Quot |
| `src/defeq.d.ts` | definitional equality, lazy delta reduction by definitional height, eta, proof irrelevance |
| `src/infer.d.ts` | type inference (and `infer only` mode) |
| `src/check.d.ts` | checking a declaration against an environment (`CheckDeclAt`, `Verified`) |
| `src/inductive.d.ts` | validating inductive types (positivity, universes), regenerating and comparing recursors |
| `src/quot.d.ts`, `src/prim.d.ts` | the Quot primitives and reserved names (Nat, String, Bool, ...) the kernel computes with, accepted only in their exact expected form |
| `src/wf.d.ts` | well-formedness of input: rejects terms not built by the kernel's constructors |
| `src/decl.d.ts` | declaration shapes and reducibility hints |
| `src/nat.d.ts`, `src/natlit.d.ts` | unary naturals (indices), decimal-string big-number arithmetic (Nat literals) |
| `src/util.d.ts`, `src/short.d.ts`, `src/index.d.ts` | helpers, the short names used by generated proof files, public exports |

Tests: `tests/*.test.ts` (run by `npm run check`): `core`, `inductive`, `level`, `natlit`,
`prim`, `quot`, `wf` (rejection of malformed input), `limit` (a declaration can't see itself
or later ones), `exports` (real Lean exports and nano-lean's fixtures with recorded
verdicts). `tests-slow/` holds heavier exports (`npm run check:slow`).

The proof data (`proof/`):

| Path | What it is |
|---|---|
| `proof/ts/<Module path>.ts`, `.api.ts` | each Lean module's declarations; its interface for importers (theorems as statements only, so each proof is checked once) |
| `proof/check/` | committed per-module check files and tsconfigs; range and pruned variants are generated |
| `proof/manifest.json` | modules, their declarations and imports |
| `proof/names.d.ts` | global name table (name -> owning module), checked for duplicates |
| `results/` | per-unit results of earlier kernels (copy to `proof/` to use them) |

Tools (`tools/`):

| Tool | What it does |
|---|---|
| `verify.mjs` | `npm run verify`: checkall sized to the machine (cores, RAM) |
| `checkall.mjs` | checks the whole proof in parallel within a memory budget, resumably; splits heavy units |
| `modcheck.mjs` | writes (and runs) the check of one module or a declaration range |
| `prune.mjs`, `apirefs.mjs` | the pruned environment a range needs (`--prune`) |
| `status.mjs` | progress summary; `--md PROGRESS.md` writes the page |
| `ranges.mjs` | result keys and declaration ranges |
| `ab.sh` | alternating A/B timing of two kernel checkouts on one unit |
| `bench.sh` | fixed benchmark declarations (`quick`, `big`, `all`) |
| `proftsc.mjs` | builds the profiling tsc (time per kernel alias) |
| `negtest.mjs` | soundness probe: theorems paired with other theorems' proofs must be rejected |
| `statement.mjs` | prints a declaration as readable Lean-like text |
| `tsc.sh` | runs the patched tsc with an unlimited stack and a large heap |
| `patch-typescript.mjs` | the only change to TypeScript: lifting its instantiation guard limits (runs on `npm install`) |
| `atomic.mjs` | atomic writes for files shared by parallel jobs |
| `ModExport.lean`, `modts.mjs`, `names.mjs` | the exporter: Lean modules -> NDJSON -> `proof/ts` (needs a Lean build of the proof) |
| `lean2ts.mjs`, `export-lean.sh` | single exports for tests (`exports/`) |
| `batch.mjs`, `genall.mjs`, `lean2ts-split.mjs`, `closure.mjs`, `ExportServer.lean`, `deps.lean` | earlier pipeline for the 59,869-file edition (kept for reference) |

Docs: [docs/scaling.md](docs/scaling.md) (how and why tsc's limits are lifted, cost
measurements), [README.md](README.md) (history and design notes),
[PROGRESS.md](PROGRESS.md) (live status).

## Sending results back

Open a pull request with the kernel change and `tools/ab.sh` numbers for several kinds of
units (typical, heavy, `Lib.*`): before and after seconds and peak memory. If you run a big
part of the proof, include your `proof/results.k*.tsv`, which also shows what is slow.
