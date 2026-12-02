#!/usr/bin/env node
// Check every module of proof/ with tsc (via tools/modcheck.mjs), in parallel, resumably.
//
//   node tools/checkall.mjs PROOF_DIR [--jobs N] [--timeout SECONDS] [--heap MB] [--chunk K] [--results FILE]
//                                     [--single-timeout SECONDS] [--retry-singles]   (timeouts: 0 = none)
//
// Results go to PROOF_DIR/results.<kernel commit>.tsv by default: verdicts belong to one
// kernel version, so run from a clean checkout (a worktree) of that commit.
//
// Modules with more than K declarations (default 120) are checked in chunks of K
// (modcheck --range), each its own tsc run: bounded memory, and big modules spread over
// cores. A unit that times out or crashes (out of memory) is split in quarters, halves or singles
// and its parts are checked next, down to single declarations (which get --single-timeout). Result keys are
// MODULE or MODULE#A-B; a module is verified when its OK ranges cover all its declarations
// (tools/ranges.mjs).
//
// Modules run cheapest first (by the size of the interfaces their check must load). Each
// result is appended to PROOF_DIR/results.tsv:  module, status, seconds, declarations,
// first error. A module already recorded as OK is skipped, so rerunning continues; failed,
// timed-out or crashed modules are retried.

import { readFileSync, appendFileSync, existsSync, readdirSync } from "node:fs";
import { join, resolve } from "node:path";
import { spawn } from "node:child_process";
import { createHash } from "node:crypto";
import { readResults, gaps, union, editionOf, covered } from "./ranges.mjs";

const args = process.argv.slice(2);
const opt = (f, d) => { const i = args.indexOf(f); return i >= 0 ? args[i + 1] : d; };
const PROOF = resolve(args[0]);
const JOBS = Number(opt("--jobs", 5)), TIMEOUT = Number(opt("--timeout", 7200)), HEAP = opt("--heap", "8000");
const CHUNK = Number(opt("--chunk", 120));
// --light-chunk K --light-mb M: ranges an earlier kernel measured below M MB get units of K.
const LIGHT_CHUNK = Number(opt("--light-chunk", 0)), LIGHT_MB = Number(opt("--light-mb", 2500));
// Single declarations get a longer timeout (they cannot be split further).
const SINGLE_TIMEOUT = Number(opt("--single-timeout", 4 * Number(opt("--timeout", 7200))));
const RETRY_SINGLES = args.includes("--retry-singles");
// --defer-big-crashes: a single declaration that ran out of memory in the big heap, or
// timed out, is set aside (no cheap-projection retry in this run): it needs a leaner kernel, and its retry would
// hold the big-heap slot for up to the single timeout. A later run without the flag retries it.
const DEFER_BIG_CRASHES = args.includes("--defer-big-crashes");
// Memory budget. Units run with --heap; a single declaration that crashes (out of memory)
// with it is retried once with --big-heap (default 12000 MB: what one job gets on a 16 GB
// PC), one at a time, in a slot of its own next to the --jobs normal ones. Peak memory of
// every unit is recorded (results column 6, MB; column 7: the heap it ran with).
const BIG_HEAP = Number(opt("--big-heap", 12000));
// --mem-budget MB: a job starts only while the memory of the running ones plus what it
// needs fits. A job's need is its heap + 500 MB of process overhead (measured peaks stay
// within it), or, with --start-mb M, M for a normal job's first attempt: most units peak far
// below their heap, so more fit. Then running jobs are measured (RSS of their process group,
// every 2 s) and count with max(need, current RSS); when the total exceeds the budget, the
// newest normal job is killed and requeued with its full need (no result is recorded: it
// says nothing about the declarations). While a big-heap retry waits, no new normal job
// starts, so they drain until it fits. --jobs caps the normal jobs. Default budget: --jobs
// normal jobs plus one big-heap job side by side.
const RESERVE = (heap) => Number(heap) + 500;
let BUDGET = Number(opt("--mem-budget", 0)) || JOBS * RESERVE(HEAP) + RESERVE(BIG_HEAP);
// --budget-file F: a number in F (MB), when present, replaces the budget; re-read every few
// seconds, so memory can be made room for (or given back) without restarting the run.
const BUDGET_FILE = opt("--budget-file");
const readBudget = () => { if (!BUDGET_FILE || !existsSync(BUDGET_FILE)) return; const b = Number(readFileSync(BUDGET_FILE, "utf8").trim()); if (b > 0 && b !== BUDGET) { console.error(`  budget ${BUDGET} -> ${b} MB`); BUDGET = b; } };
readBudget();
const START_MB = Number(opt("--start-mb", 0));
// A job that needs more than the whole budget would wait forever: refuse up front.
for (const [what, h] of [["--heap", HEAP], ["--big-heap", BIG_HEAP]])
  if (RESERVE(h) > BUDGET) { console.error(`${what} ${h} MB needs ${RESERVE(h)} MB, more than the memory budget (${BUDGET} MB): lower ${what} or raise --mem-budget`); process.exit(2); }
const EARLY_S = Number(opt("--early-crash", 180));
// --prune: pruned environments (modcheck --prune; needs PROOF_DIR/apirefs.tsv, tools/apirefs.mjs).
const PRUNE = args.includes("--prune") ? ["--prune"] : [];
const REPO = resolve(new URL("..", import.meta.url).pathname);
const m = JSON.parse(readFileSync(join(PROOF, "manifest.json"), "utf8")).modules;
import { execFileSync } from "node:child_process";
// Verdicts belong to the kernel: results are named by the git hash of src/ (the kernel's
// tree), so commits that change only tools or docs continue the same run.
const commit = "k" + execFileSync("git", ["-C", REPO, "rev-parse", "--short=12", "HEAD:src"], { encoding: "utf8" }).trim();
const dirty = execFileSync("git", ["-C", REPO, "status", "--porcelain", "--", "src"], { encoding: "utf8" }).trim();
if (dirty) { console.error(`kernel (src/) has uncommitted changes; refusing to record verdicts:\n${dirty}`); process.exit(2); }
const results = resolve(opt("--results", join(PROOF, `results.${commit}.tsv`)));
console.error(`kernel ${commit}; results -> ${results}`);
const count = (x) => m[x]?.decls.length ?? 0, edition = editionOf(m);
const R = existsSync(results) ? readResults(readFileSync(results, "utf8"), count, edition) : { okR: new Map(), failR: new Map(), last: new Map() };
const ok = new Set([...R.last].filter(([, r]) => r.st === "OK").map(([k]) => k));

// Order of work, from the results of earlier kernels (the other results.k*.tsv; --no-prior
// ignores them): first what failed there (what a new kernel is usually made for), then what
// no kernel has checked yet (where new failures come from), then what an earlier kernel
// already verified. Only this kernel's own results count as verified: earlier ones only
// order the work, so a final verdict is still one kernel's over the whole proof.
const overlaps = (iv, a, b) => (iv ?? []).some((f) => f.a < b && a < f.b);
const covers = (iv, a, b) => (iv ?? []).some((f) => f.a <= a && b <= f.b);
const prior = { ok: new Map(), fail: new Map(), rows: new Map() };
if (!args.includes("--no-prior")) {
  for (const f of readdirSync(PROOF).filter((f) => /^results\.k[0-9a-f]+\.tsv$/.test(f) && join(PROOF, f) !== results)) {
    const P = readResults(readFileSync(join(PROOF, f), "utf8"), count, edition);
    for (const [x, iv] of P.okR) (prior.ok.get(x) ?? prior.ok.set(x, []).get(x)).push(...iv);
    for (const [x, iv] of P.okR) (prior.rows.get(x) ?? prior.rows.set(x, []).get(x)).push(...iv);
    for (const [x, iv] of P.failR) (prior.fail.get(x) ?? prior.fail.set(x, []).get(x)).push(...iv.filter((f) => f.st === "TIMEOUT" || f.st === "CRASH"));
  }
  for (const [x, iv] of prior.ok) prior.ok.set(x, union(iv));
  // A failure that some kernel has since verified (all of its range) is not an open
  // problem: it orders as verified, so a new kernel starts on what no kernel has passed.
  for (const [x, iv] of prior.fail) prior.fail.set(x, iv.filter((f) => !covers(prior.ok.get(x), f.a, f.b)));
}
/** 0: failed with an earlier kernel; 1: never checked; 2: verified by an earlier kernel. */
// What an earlier kernel measured for [a, b): its OK rows' time, prorated by overlap.
const priorTime = (x, a, b) => (prior.rows.get(x) ?? []).reduce((s, r) => s + (r.b > r.a ? r.t * Math.max(0, Math.min(b, r.b) - Math.max(a, r.a)) / (r.b - r.a) : 0), 0);
// Heavy there (near the normal heap, or long): such a range starts at half its size here,
// so it fits instead of crashing first and being bisected.
const HEAVY = (r) => (r.peak ?? 0) > Number(HEAP) - 200 || r.t > 600;
const priority = (x, a, b) => overlaps(prior.fail.get(x), a, b) ? 0 : covers(prior.ok.get(x), a, b) ? 2 : 1;

// Cost: bytes of the interfaces in the transitive closure plus the module itself.
const memo = new Map();
const clo = (x) => { if (memo.has(x)) return memo.get(x); const s = new Set(); for (const u of m[x].uses) { s.add(u); for (const v of clo(u)) s.add(v); } memo.set(x, s); return s; };
const cost = (x) => { let b = m[x].bytes; for (const u of clo(x)) b += m[u].apiBytes ?? m[u].bytes; return b; };
const units = [];
// Units of their own: the kernel itself, fully type-checked (proof checks load its
// declaration files without re-checking them, skipLibCheck), and the global name table
// (tools/names.mjs), which must be free of duplicates.
if (!ok.has("@kernel")) units.push({ key: "@kernel", tsconfig: join(REPO, "kernel.tsconfig.json"), decls: 0, cost: -2 });
// names.d.ts changes when declarations are added (split modules): its check counts only for
// the edition it ran on (the file's hash, recorded like a module's).
const namesEd = createHash("sha1").update(readFileSync(join(PROOF, "names.d.ts"))).digest("hex").slice(0, 12);
if (!(R.last.get("@names")?.st === "OK" && R.last.get("@names")?.ed === namesEd))
  units.push({ key: "@names", tsconfig: join(PROOF, "names.tsconfig.json"), decls: 0, cost: -1, ed: namesEd });
// Per module: the declarations not yet covered by OK results, in ranges of at most CHUNK
// declarations, or smaller where a range already timed out or crashed (it is bisected:
// half its size). A single declaration that already failed that way is retried only with
// --retry-singles (it is a kernel worklist item, not a scheduling problem).
const unitFor = (x, a, b) => {
  const n = count(x), whole = a === 0 && b === n;
  return { key: whole ? x : `${x}#${a}-${b}`, mod: x, a, b, args: whole ? [] : ["--range", `${a}:${b}`], decls: b - a, cost: cost(x), pri: priority(x, a, b) };
};
let skippedSingles = 0;
const bigQ = [];
// Size-aware packing of never-checked ranges (no measurement to go by): a declaration's
// size is the number of term nodes of its value and type with sharing (each shared alias of
// the generated file counted once). Measured: below 3k nodes 2-10% of single declarations
// need more than a 5 GB heap, above 20k over half, above 40k 80%. --dag-max N: a unit's
// declarations total at most N nodes; --dag-alone A: a declaration of A nodes or more runs
// alone; --dag-big B: one of B nodes or more goes straight to the big heap, without first
// crashing the normal one. 0 (default): off.
const PIECE_CHUNK = Number(opt("--piece-chunk", 1));
const DAG_MAX = Number(opt("--dag-max", 0)), DAG_ALONE = Number(opt("--dag-alone", 0)), DAG_BIG = Number(opt("--dag-big", 0));
const dagMemo = new Map();
function dagSizes(x) {
  if (dagMemo.has(x)) return dagMemo.get(x);
  const src = readFileSync(join(PROOF, m[x].ts), "utf8"), def = new Map();
  for (const l of src.split("\n")) { const d = l.match(/^type (\$\w+) = (.*);$/); if (d) def.set(d[1], d[2]); }
  const alias = new Map([...src.matchAll(/^"([^"]+)": (\$\w+);$/gm)].map((d) => [d[1], d[2]]));
  const sizes = m[x].decls.map((n) => {
    const seen = new Set(), st = [alias.get(n)]; let s = 0;
    while (st.length) { const y = st.pop(); if (!y || seen.has(y)) continue; seen.add(y); const b = def.get(y); if (!b) continue; s += (b.match(/</g) || []).length; for (const r of b.match(/\$\w+/g) || []) st.push(r); }
    return s;
  });
  dagMemo.set(x, sizes); return sizes;
}
// A single declaration that fails for resources (not a verdict) is retried in the big-heap
// slot: out of memory -> the big heap; still failing, or timed out -> the big heap with
// Lean's conversion strategy (modcheck --cheap-proj; sound either way). Then it is a
// kernel worklist item.
function nextStage(f) {
  if (f.st !== "CRASH" && f.st !== "TIMEOUT") return null;
  if (f.cp) return null;
  if (DEFER_BIG_CRASHES && f.st === "CRASH" && (f.heap ?? 0) >= BIG_HEAP) return null;
  // and a timeout (its retry would hold a slot for another --single-timeout: in practice a
  // computation the kernel does slowly, e.g. reflection arithmetic, not a memory problem)
  if (DEFER_BIG_CRASHES && f.st === "TIMEOUT") return null;
  if (f.st === "CRASH" && (f.heap ?? 0) < BIG_HEAP) return { heap: BIG_HEAP };
  return { heap: BIG_HEAP, cp: true };
}
// --modules RE / --skip RE: only modules whose name matches RE / none that match (to split
// the proof between machines without overlap, e.g. --modules '^New\.' on one, --skip '^New\.'
// on the other; then copy one machine's results.k*.tsv into the other's proof/).
const ONLY = opt("--modules") ? new RegExp(opt("--modules")) : null, SKIP = opt("--skip") ? new RegExp(opt("--skip")) : null;
for (const x of Object.keys(m)) {
  if ((ONLY && !ONLY.test(x)) || (SKIP && SKIP.test(x))) continue;
  const n = count(x);
  if (n === 0) continue;
  const fails = (R.failR.get(x) ?? []).filter((f) => f.st === "TIMEOUT" || f.st === "CRASH");
  for (const g of gaps(n, R.okR.get(x) ?? [])) {
    for (let a = g.a; a < g.b;) {
      // largest allowed size here: CHUNK, halved below any failed range containing a
      let size = CHUNK;
      // Light there (every earlier measurement of [a, a + LIGHT_CHUNK) below LIGHT_MB): a
      // larger unit, fewer environment loads (each a few seconds of a Mathlib unit).
      if (LIGHT_CHUNK > CHUNK) {
        const rows = (prior.rows.get(x) ?? []).filter((r) => r.a < a + LIGHT_CHUNK && a < r.b);
        if (covers(prior.ok.get(x), a, Math.min(g.b, a + LIGHT_CHUNK)) && rows.length && rows.every((r) => (r.peak ?? Infinity) < LIGHT_MB)) size = LIGHT_CHUNK;
      }
      for (const f of fails) if (f.a <= a && a < f.b) size = Math.min(size, Math.max(1, Math.floor((f.b - f.a) / 2)));
      // an earlier kernel's failures: start at the size they were bisected to there
      for (const f of prior.fail.get(x) ?? []) if (f.a <= a && a < f.b) size = Math.min(size, f.b - f.a);
      for (const r of prior.rows.get(x) ?? []) if (HEAVY(r) && r.a <= a && a < r.b) size = Math.min(size, Math.max(1, Math.floor((r.b - r.a) / 2)));
      // Split pieces (THM._split_<i>, tools/split.sh) run in blocks of at most --piece-chunk
      // (default 1): each is a part of a proof too heavy as a whole; large pieces in blocks ran
      // out of memory (~5 min each) before being split down anyway, while a proof split into
      // hundreds of small pieces needs blocks. Pieces and other declarations never share a unit.
      const piece = (i) => /\._split_(\d+|alt)$/.test(m[x].decls[i]);
      if (piece(a)) size = Math.min(size, PIECE_CHUNK);
      // nor run into one: a unit ends where an earlier kernel's failed range starts or ends
      let b = Math.min(g.b, a + size);
      for (let i = a + 1; i < b; i++) if (piece(i) !== piece(a)) { b = i; break; }
      for (const f of prior.fail.get(x) ?? []) for (const c of [f.a, f.b]) if (a < c && c < b) b = c;
      for (const r of prior.rows.get(x) ?? []) if (HEAVY(r)) for (const c of [r.a, r.b]) if (a < c && c < b) b = c;
      if ((DAG_MAX || DAG_ALONE || DAG_BIG) && priority(x, a, b) === 1 && !fails.some((f) => f.a < b && a < f.b)) {
        const d = dagSizes(x), alone = (i) => (DAG_ALONE && d[i] >= DAG_ALONE) || (DAG_BIG && d[i] >= DAG_BIG);
        if (alone(a)) b = a + 1;
        else { let s = d[a]; for (let i = a + 1; i < b; i++) { if (alone(i) || (DAG_MAX && s + d[i] > DAG_MAX)) { b = i; break; } s += d[i]; } }
        if (b - a === 1 && DAG_BIG && d[a] >= DAG_BIG) { bigQ.push({ ...unitFor(x, a, b), heap: BIG_HEAP }); a = b; continue; }
      }
      // its furthest stage so far (cheap projections, else the largest heap), not its first
      const f1 = fails.filter((f) => f.a === a && f.b === a + 1).sort((f, g) => (g.cp ? 1e9 : 0) + (g.heap ?? 0) - ((f.cp ? 1e9 : 0) + (f.heap ?? 0)))[0];
      if (b - a === 1 && f1 && !RETRY_SINGLES) {
        const nx = nextStage(f1);
        if (nx) bigQ.push({ ...unitFor(x, a, b), ...nx }); else skippedSingles++;
        a = b; continue;
      }
      units.push(unitFor(x, a, b));
      a = b;
    }
  }
}
// --plan MODULE: print that module's units and exit.
if (opt("--plan")) { for (const u of units.filter((u) => u.mod === opt("--plan"))) console.log(`${u.key}\tpriority ${u.pri}`); process.exit(0); }
// Within the last group (verified by an earlier kernel), longest first by what was measured
// there, so the run does not end with one long unit and idle slots.
for (const u of units) if (u.pri === 2) u.est = priorTime(u.mod, u.a, u.b);
units.sort((a, b) => (a.pri ?? -1) - (b.pri ?? -1) || (a.pri === 2 ? b.est - a.est : 0) || a.cost - b.cost || (a.key < b.key ? -1 : 1));
// --no-recheck: leave out what an earlier kernel already verified (priority 2): check only
// what failed or no kernel has checked yet (re-checking everything with this kernel, for a
// one-kernel verdict, is then a later run without the flag).
if (args.includes("--no-recheck")) { const n = units.length; units.splice(0, n, ...units.filter((u) => u.pri !== 2)); console.error(`--no-recheck: ${n - units.length} units an earlier kernel verified left out`); }
// --dry: print the order of work (key, priority, earlier measured seconds) and exit.
if (args.includes("--dry")) { for (const u of bigQ) console.log(`${u.key}\tbig`); for (const u of units) console.log(`${u.key}\t${u.pri ?? ""}\t${u.est?.toFixed(0) ?? ""}`); process.exit(0); }
const todo = units;
const modsLeft = new Set(units.filter((u) => u.mod).map((u) => u.mod)).size;
const byPri = [0, 1, 2].map((p) => units.filter((u) => u.pri === p).length);
console.error(`order: ${byPri[0]} units that failed with an earlier kernel, ${byPri[1]} never checked, ${byPri[2]} verified by an earlier kernel; ${bigQ.length} single declarations queued for the big heap`);
console.error(`${Object.keys(m).length} modules, ${Object.keys(m).length - modsLeft} without unchecked ranges, ${todo.length} units (<= ${CHUNK} declarations) to check, up to ${JOBS} at a time within ${BUDGET} MB${START_MB ? ` (first attempts counted at ${START_MB} MB, then measured)` : ""}` +
  (skippedSingles ? `; ${skippedSingles} single declarations that failed before skipped (--retry-singles)` : ""));

let next = 0, done = 0, okNow = 0, bad = 0;
// Progress over the whole proof: declarations verified by this kernel (its results file,
// this run's verdicts included) out of all declarations of the manifest, kept per module.
const ALL = Object.keys(m).reduce((s, x) => s + count(x), 0);
const okIv = new Map([...R.okR].map(([x, iv]) => [x, [...iv]]));
const covMod = new Map([...okIv].map(([x, iv]) => [x, Math.min(count(x), covered(count(x), iv))]));
let verified = [...covMod.values()].reduce((a, b) => a + b, 0), verifiedAtStart = verified;
const addOk = (x, a, b) => {
  const iv = okIv.get(x) ?? okIv.set(x, []).get(x); iv.push({ a, b });
  const c = Math.min(count(x), covered(count(x), iv)); verified += c - (covMod.get(x) ?? 0); covMod.set(x, c);
};
const progress = () => `verified ${verified.toLocaleString("en")}/${ALL.toLocaleString("en")} declarations (${(100 * verified / ALL).toFixed(1)}%, +${(verified - verifiedAtStart).toLocaleString("en")} in this run)`;
console.error(`[0.0 min] ${progress()}`);
const t0 = Date.now();
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const running = new Map(); // process group -> { u, need, rss, t, big, evicted }
let bigWaiting = false, evictions = 0, normalDone = false;
// A job counts with its estimated need while it starts, then (after a minute, measured)
// with its memory plus GROW_MB of headroom: estimates (a percentile of recent peaks) left
// cores idle while the jobs in hand used far less. The watchdog still evicts the newest
// job if the measured total exceeds the budget.
const GROW_MB = 700;
// Big-heap jobs too, with more headroom: they reserved their whole heap (12.5 GB) to the
// end, though most peak at 8-10 GB, so two of them left room for one normal job in heavy
// stretches. If one grows past its headroom, the watchdog requeues the newest normal job.
const BIG_GROW_MB = 2000;
const inUse = () => { let s = 0; const now = Date.now(); for (const j of running.values()) s += (START_MB && now - j.t > 60000 && j.rss > 0) ? Math.max(j.rss + (j.big ? BIG_GROW_MB : GROW_MB), 1000) : Math.max(j.need, j.rss); return s; };
const normalsRunning = () => [...running.values()].filter((j) => !j.big).length;
// A first attempt's need: the 75th percentile of the last 20 measured peaks (+300 MB), at
// least --start-mb and at most the full reservation.
const recentPeaks = [];
const startNeed = () => { const s = [...recentPeaks].sort((a, b) => a - b); return Math.min(RESERVE(HEAP), Math.max(START_MB, s.length ? s[Math.floor(s.length * 0.75)] + 300 : 0)); };
const needOf = (u) => u.heap || u.evictions || !START_MB ? RESERVE(u.heap ?? HEAP) : startNeed();
const peakOf = (out) => { const m = out.match(/tsc peak RSS: (\d+) KB/); return m ? Math.round(Number(m[1]) / 1024) : undefined; };
const tsconfigOf = (u) => join(PROOF, "check", ...u.mod.split(".").slice(0, -1), "tsconfig." + u.mod +
  (u.args.length ? `.r${u.a}-${u.b}` : "") + (PRUNE.length ? ".pruned" : "") + (u.cp ? ".cp" : "") + ".json");
async function run() {
  for (;;) {
    if (next >= todo.length) {
      if (normalsRunning() === 0) { normalDone = true; return; }
      await sleep(3000); continue; // a running job may still requeue or split
    }
    if (bigWaiting || normalsRunning() >= JOBS || inUse() + needOf(todo[next]) > BUDGET) { await sleep(3000); continue; }
    check(todo[next++], false);
    await sleep(1000); // let its memory show before the next start
  }
}
// The big-heap slots: single declarations that ran out of memory with the normal heap, up
// to --big-jobs at a time (default 2: two 12 GB heaps fit a 30 GB budget), each once its
// memory is free. Heavy stretches of the proof (many 10 GB declarations in a row) queued
// here one at a time before.
const BIG_JOBS = Number(opt("--big-jobs", 2));
async function runBig() {
  let bigRunning = 0;
  for (;;) {
    if (bigQ.length && bigRunning < BIG_JOBS) {
      bigWaiting = true;
      while (inUse() + needOf(bigQ[0]) > BUDGET) await sleep(3000);
      bigWaiting = false;
      bigRunning++;
      check(bigQ.shift(), true).finally(() => { bigRunning--; });
      await sleep(1000); // let its memory show before the next start
      continue;
    }
    if (normalDone && !bigQ.length && bigRunning === 0) return;
    await sleep(bigQ.length ? 3000 : 20000);
  }
}
// The memory watchdog (only with --start-mb: otherwise every job reserves its full heap).
// Always on (also without --start-mb, where every job counts with its full heap): it records
// peaks, stops a job that thrashes at its heap limit, and requeues the newest job if the
// processes still outgrow the budget (V8 can use some memory beyond its heap).
let lastBeat = Date.now();
const watch = setInterval(() => {
  readBudget();
  if (Date.now() - lastBeat >= 300000) {
    lastBeat = Date.now();
    console.error(`[${((Date.now() - t0) / 60000).toFixed(1)} min] ${progress()}; units ${done}/${todo.length}, ${running.size} running (${Math.round(inUse())} MB of ${BUDGET}), ${bigQ.length} waiting for the big heap`);
  }
  if (!running.size) return;
  let ps; try { ps = execFileSync("ps", ["-eo", "pgid=,rss="], { encoding: "utf8" }); } catch { return; }
  const rss = new Map(), top = new Map();
  for (const l of ps.split("\n")) { const [g, r] = l.trim().split(/\s+/).map(Number); if (running.has(g)) { rss.set(g, (rss.get(g) ?? 0) + r / 1024); top.set(g, Math.max(top.get(g) ?? 0, r / 1024)); } }
  let total = 0;
  const now = Date.now();
  for (const [g, j] of running) {
    j.rss = rss.get(g) ?? j.rss; total += j.rss;
    // A normal-heap job whose tsc stays at its heap limit (+250 MB) for EARLY_S seconds is
    // stopped as a CRASH (out of memory: bisected, or a single declaration moves on to the
    // big heap) instead of thrashing in GC until it runs out.
    const p = top.get(g) ?? 0; j.maxRss = Math.max(j.maxRss ?? 0, p);
    if (j.big || j.early || !EARLY_S) continue;
    if (p >= Number(j.u.heap ?? HEAP) + 250) { j.highSince ??= now; if (now - j.highSince > EARLY_S * 1000) { j.early = true; console.error(`  ${j.u.key}: at its heap limit for ${EARLY_S} s, stopped (CRASH)`); try { process.kill(-g, "SIGKILL"); } catch {} } }
    else j.highSince = undefined;
  }
  if (total <= BUDGET || [...running.values()].some((j) => j.evicted)) return;
  const victim = [...running.entries()].filter(([, j]) => !j.big).sort((a, b) => b[1].t - a[1].t)[0];
  if (!victim) return;
  victim[1].evicted = true; evictions++;
  console.error(`  memory ${Math.round(total)} MB > ${BUDGET} MB: requeue ${victim[1].u.key} (${Math.round(victim[1].rss)} MB)`);
  try { process.kill(-victim[0], "SIGKILL"); } catch {}
}, 2000);
function check(u, big) {
  const mod = u.key, heap = String(u.heap ?? HEAP);
  return new Promise((res) => {
    const t = Date.now();
    const p = u.tsconfig ?
      spawn(join(REPO, "tools/tsc.sh"), ["-p", u.tsconfig], { env: { ...process.env, TSC_HEAP_MB: heap, TSC_PEAK: "1" }, detached: true }) :
      // modcheck only writes the check files (--no-run) and exits, so its memory (the
      // pruned environment's construction) is free before tsc starts on them.
      spawn("bash", ["-c", 'node "$0" "$@" --no-run && exec "$TSC_SH" -p "$TSCONFIG"', join(REPO, "tools/modcheck.mjs"), PROOF, u.mod, ...u.args, ...PRUNE, ...(u.cp ? ["--cheap-proj"] : [])],
        { env: { ...process.env, TSC_HEAP_MB: heap, TSC_PEAK: "1", TSC_SH: join(REPO, "tools/tsc.sh"), TSCONFIG: tsconfigOf(u) }, detached: true });
    const job = { u, need: needOf(u), rss: 0, t, big, evicted: false };
    running.set(p.pid, job);
    let out = "";
    p.stdout.on("data", (d) => (out += d)); p.stderr.on("data", (d) => (out += d));
    // Kill the whole process group on timeout: modcheck and the tsc it started.
    // (a limit of 0: none; a slow machine then just takes longer)
    const limit = u.decls === 1 ? SINGLE_TIMEOUT : TIMEOUT;
    const timer = limit > 0 ? setTimeout(() => { try { process.kill(-p.pid, "SIGKILL"); } catch {} }, limit * 1000) : null;
    p.on("close", (code, sig) => {
      clearTimeout(timer);
      running.delete(p.pid);
      if (job.evicted) { todo.splice(next, 0, { ...u, evictions: (u.evictions ?? 0) + 1 }); return res(); }
      const secs = ((Date.now() - t) / 1000).toFixed(1);
      const status = job.early ? "CRASH" : sig ? "TIMEOUT" : code === 0 ? "OK" : / error TS\d+/.test(out) ? "FAILED" : "CRASH";
      const errLine = out.split("\n").find((l) => / error TS\d+:/.test(l))?.replace(/^.*error TS\d+: /, "");
      const err = job.early ? `stopped early: at the heap limit for ${EARLY_S} s` : status === "OK" ? "" : (errLine ?? out.split("\n").filter((l) => l && !l.startsWith("tsc peak RSS")).pop() ?? "").trim().slice(0, 300);
      if (status === "OK" && u.mod) addOk(u.mod, u.a, u.b);
      if (status === "OK" && peakOf(out)) recentPeaks.push(peakOf(out)), recentPeaks.length > 20 && recentPeaks.shift();
      const peakMB = peakOf(out) ?? (job.maxRss ? Math.round(job.maxRss) : "");
      appendFileSync(results, `${mod}\t${status}\t${secs}\t${u.decls}\t${err.replace(/\t/g, " ")}\t${peakMB}\t${heap}\t${u.cp ? "cp" : ""}\t${u.mod ? edition(u.mod)?.ed ?? "" : u.ed ?? ""}\n`);
      done++; if (status === "OK") okNow++; else bad++;
      // Too heavy as one unit: bisect, and check the halves next (piecewise down to
      // single declarations).
      if (u.mod && u.decls === 1) {
        const nx = nextStage({ st: status, heap: Number(heap), cp: !!u.cp });
        if (nx) { bigQ.push({ ...u, ...nx }); console.error(`  ${mod}: retry with ${nx.heap} MB heap${nx.cp ? ", cheap projections" : ""}`); }
        else if (status === "CRASH" || status === "TIMEOUT") console.error(`  ${mod}: set aside (kernel worklist)`);
      }
      // Quarters for 8+ declarations: memory adds up over a unit's declarations and a
      // crash comes only after many minutes, so one split level less saves a crash.
      // Units of up to 5 go straight to single declarations: a small unit that fails
      // usually holds one heavy declaration, which would otherwise time out again at
      // every halving (900 s each) before it runs alone with the single timeout.
      if ((status === "TIMEOUT" || status === "CRASH") && u.mod && u.decls > 1) {
        const k = u.decls >= 8 ? 4 : u.decls <= 5 ? u.decls : 2, cuts = [...Array(k + 1).keys()].map((i) => u.a + Math.floor((u.decls * i) / k));
        todo.splice(next, 0, ...cuts.slice(0, -1).map((c, i) => unitFor(u.mod, c, cuts[i + 1])));
        console.error(`  split ${mod} into ${cuts.slice(0, -1).map((c, i) => c + "-" + cuts[i + 1]).join(", ")}`);
      }
      if (done % 50 === 0 || status !== "OK")
        console.error(`[${((Date.now() - t0) / 60000).toFixed(1)} min] ${progress()}; units ${done}/${todo.length} (${okNow} OK, ${bad} not): ${mod} ${status} ${secs}s ${err.slice(0, 120)}`);
      res();
    });
  });
}
// Stopped (Ctrl-C, kill): stop the running jobs too (their process groups); rerun continues.
for (const sig of ["SIGINT", "SIGTERM", "SIGHUP"]) process.on(sig, () => { for (const g of running.keys()) try { process.kill(-g, "SIGKILL"); } catch {} process.exit(130); });
await Promise.all([run(), runBig()]);
if (watch) clearInterval(watch);
console.error(`done: ${okNow} OK, ${bad} not OK of ${todo.length} units in ${((Date.now() - t0) / 60000).toFixed(1)} min; ${progress()}`);
