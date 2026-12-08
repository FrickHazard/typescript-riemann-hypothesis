# Proving the Riemman Hypothesis in TypeScript

All proof files in .ts and a single tsc -b call verifies that the Riemann Hypothesis is true

Tired of feeling like you can can't participate in Mathematics ? Know some Javascript and want to get in on that AI math proof action? Want to recklessly burn compute to do something tremendously inefficient ?  This project is for you!  Using nothing more than the TypeScript type system you can verify the proof of one of mathematics most seminal problems.

Credit to https://github.com/jakeroggenbuck for coming up with this idea.

## Details

A LEAN style kernel in pure typescript types (Calculus of Inductive Construction) [kernel](/src).  This kernel is heavily based off of [nano-lean](https://github.com/sdiehl/nano-lean/tree/a9f57bb98ef52713ff24a248c50189de0faa8502).

The entire Riemann hypothesis [proof](/proof) exported fully into typescript types that the kernel can check. It is about 1.5 GB of typescript as stored in the repo, and about 16 GB once inflated into the `tsc -b` projects that are checked (`npm run inflate`, see below).

Export tools that allow you to convert LEAN proofs into typescript for theoretically any proof.

We rely heavily on [grh](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) which follows a more compact cleaned up version of the Riemann hypothesis in LEAN.

In order to make this project work there are many hacks involved. Some notable ones are: rewriting LEAN proofs to be more efficient, splitting proofs into independent TypeScript projects with cached d.ts files, patching TSC recursion limits, and trying to optimize the kernel based on how TypeScripts type system works.  If I were to described this project it is like 200k memory leaking balloons that we cache results from right before the computer catches fire.

## Why

Sometimes a intrusive thought compels you do to something silly. The TypeScript compiler was not designed to prove theorems however it is Turing complete which means you can use it to do anything (including run [DOOM](https://github.com/MichiganTypeScript/typescript-types-only-wasm-runtime)).  Just because you can do something doesn't mean you should, this project is an example of something you should not do.  Probably. Most definitely no do.

## How to run


You will need 16gb of ram, about 30 GB of free disk and, a lot of patience. It will take several days depending on your system. The last run took me 300 core hours in total with not so good parallelism: about two orders of magnitude slower than checking the same proof with Lean.

```sh
git clone https://github.com/FrickHazard/typescript-riemann-hypothesis.git
cd typescript-riemann-hypothesis
npm install
npm run inflate   # expand the proof into tsc -b projects (proof/build/, ~16 GB of disk, ~12 min)
npm run verify    # check them with tsc -b
```

**`npm run inflate`** expands the compact proof into the projects `tsc -b` checks, under
`proof/build/`: for each module, one project for its declarations and environment, one small
project per unit (a range of declarations, each checked against everything before it), and a
`cover` project that checks every declaration is in some unit. The units come from
`proof/plan.tsv`, which only this step reads: ranges measured to fit a 12 GB heap. `tsc`
itself reads only TypeScript and `tsconfig` files. Inflating is incremental: after the proof
changes, run it again and only what changed is rewritten.

**`npm run verify`** then checks them. `tools/tsc.sh -b proof/build` alone would check
everything, one project at a time; its memory is the heaviest single project (at most about
12.7 GB, with the default 12 GB heap), not the sum. One at a time is slow (about 290 hours of
measured time), so `npm run verify` runs the same projects in parallel processes that fit
your memory, starting with units never checked before. It is made to finish on any machine
with 16 GB of memory, however slowly: each process is counted with its full heap, there are
no timeouts, and a unit that runs out of memory is built again with a 13 GB heap (12 GB on a
16 GB machine; `npm run verify -- --big-heap MB` to choose). It is
resumable: every finished project keeps its `.tsbuildinfo`, so stop it at any time and run it
again to continue. The verdict is the exit status of one final `tsc -b proof/build`. (It runs
`npm run inflate` first if the projects are missing or out of date. `npm run verify:checkall`
is the earlier runner, tools/checkall.mjs.)

**Under the hood it is only `tsc -b`.** `npm run verify` is a scheduler: it runs
`tools/tsc.sh -b <group of projects> --verbose` in parallel processes, reads the
`Building project …` / `is up to date` lines to count finished units, and prints a progress line
every 5 minutes and a `FAILED` line for any type error. The heap sizes only cap each process's
memory; they never change a verdict. To skip the scheduler and run plain `tsc -b` yourself, one
project at a time, with each project's status printed:

```sh
caffeinate -dims tools/tsc.sh -b proof/build --verbose   # caffeinate (macOS) keeps the machine awake
```

It first lists every project in the build, then prints a line for each project as it is
checked or found up to date. Every finished project writes its `.tsbuildinfo`, so the count of
those files (out of about 20,000: one project per module plus one per unit) is a progress meter
you can watch from another terminal:

```sh
while true; do date; find proof/build -name '*.tsbuildinfo' | wc -l; sleep 60; done
```

On macOS, `tools/tsc.sh` runs tsc in a worker thread (tools/tscw.mjs, for its stack), and a
busy worker's output can reach the terminal late, in bursts or only at the end. The
`.tsbuildinfo` count is always current. Exit status 0 means every declaration was checked.

**The proof expands on your machine.** The repo holds the proof compactly: `proof/ts`, 1.6 GB
of TypeScript, one file per Lean module. `npm run inflate` expands it into `proof/build/`, about
16 GB of disk (14.7 GB measured on macOS), because every module gets its own copy of the declarations it depends on (and only
those). Then `tsc -b` writes its outputs next to it (`proof/build/_out`, about as large again).
So plan on roughly 30 GB of free disk as well as 16 GB of memory. `proof/build/` is not
committed, since anyone can regenerate it from `proof/ts`.

The copies exist because `tsc` loads every file it imports in full. A Lean module's
declarations can reach thousands of other modules, but they use only a small part of each.
Importing whole module files would load all of them and outgrow a 12 GB heap. One file per
declaration, imported instead of copied, would let `tsc`'s own imports do the selecting and
keep the expanded tree close to the size of `proof/ts`; not yet measured.

Some theorems are too heavy for a 12 GB heap as Lean exports them. They are re-exported
(`tools/split.sh`, `tools/split-targets.tsv`) with large sub-proofs as auxiliary theorems
`THM._split_<i>`, or with a replacement proof of the same statement (`tools/alt`, for example a
`ring` step that multiplied out `(N + t + 3)^27` into 2 million nodes). Statements are
unchanged and the kernel checks every piece, so a wrong split can only fail the check.

## Helpful resources:
* A repo that implements WASM in Typescript Types: https://github.com/MichiganTypeScript/typescript-types-only-wasm-runtime
* List and benchmark for LEAN kernels: https://github.com/leanprover/lean-kernel-arena
* The community REPO with clean up for LEAN proof: https://github.com/leanprover-community/riemann-hypothesis/tree/main
* LEAN MathLib : https://github.com/leanprover-community/mathlib4
* Compact shorter proof: https://github.com/lsernau/grh-lean

## Development

```sh
npm install          # also patches TypeScript's instantiation limits (docs/scaling.md)
npm run check        # kernel tests + real Lean exports, ~3 min
npm run check:slow   # heavier exports, ~7 min
```

Lean exports: `tools/export-lean.sh Init Nat.add_comm` (see exports/README.md).

**Want to help make it faster?** See [CONTRIBUTING.md](CONTRIBUTING.md): setup, checking
parts of the proof, A/B timing and profiling, recipes, a map of the files, and open ideas.
