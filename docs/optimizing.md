# Helping make the kernel faster

The goal: `tsc` alone verifies the whole Riemann Hypothesis proof (222,121 Lean
declarations, exported to TypeScript in `proof/`) in about a day on one machine, with every
check unit fitting a 16 GB PC (one `tsc` with a 12 GB heap). The kernel is a Lean kernel
written in TypeScript types (`src/*.d.ts`). TypeScript 6.0.3 is patched only to lift its
instantiation and depth limits (`tools/patch-typescript.mjs`, `docs/scaling.md`). Nothing
else in `tsc` may change, so all speed has to come from how the kernel is written (and,
later, from how the proof is exported).

Where it stands: [PROGRESS.md](../PROGRESS.md). On 2026-11-28 the current kernel
(`k380dfcf2baba`) had verified 17.5% of the declarations in 53.5 core-hours, with no
declaration rejected. At about 4 s per declaration (8.5 s in the Riemann Hypothesis part),
the rest needs about 260 core-hours. That is too slow: we want 5-10x.

## Setup

```sh
git clone https://github.com/FrickHazard/typescript-riemann-hypothesis.git   # proof/ is ~1.7 GB
cd typescript-riemann-hypothesis
npm install            # installs TypeScript 6.0.3 and patches its limits
npm run check          # kernel tests (incl. rejection tests) + real Lean exports, ~3 min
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

The whole proof, resumably, in parallel, within a memory budget (adjust to your machine;
the numbers are what a 46 GB box with 12 cores runs with, under a 30 GB budget):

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
- `G` as a conditional (`K extends keyof E ? E[K] : never`): 43% slower on heavy units.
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

## Sending results back

Open a pull request with the kernel change and `tools/ab.sh` numbers for several kinds of
units (typical, heavy, `Lib.*`): before and after seconds and peak memory. If you run a big
part of the proof, include your `proof/results.k*.tsv`, which also shows what is slow.
