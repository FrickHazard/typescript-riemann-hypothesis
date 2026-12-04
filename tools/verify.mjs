#!/usr/bin/env node
// npm run verify: check the whole proof with `tsc -b` on this machine.
//
// The check is the generated projects of proof/build/ (npm run inflate, tools/inflate.mjs,
// run first if needed): `tools/tsc.sh -b proof/build` alone checks everything, one project at a
// time. This script runs the same projects faster and so that they always finish:
//
//  - Parallel: first each module's own project (its declarations and environment, which
//    all its units reference) is built, modules dealt over the processes; then the units are
//    dealt into groups (by measured time), each built by its own `tsc -b` process. A unit's
//    only reference is then up to date, so groups never race, also over one module's units.
//    Units the plan has no measurement for (never checked in this edition) go first. As many groups run
//    as the memory budget holds (75% of the memory this process may use, RAM or a cgroup
//    limit, minus 2 GB), counting each process with its full heap.
//  - Memory: a group's process has a 6 GB heap; units measured above 4 GB, and any unit
//    that runs out of memory there, are built afterwards with a 13 GB heap (12 GB, what one
//    process gets, on a 16 GB PC; --big-heap MB). A unit that does not fit that either is reported, and
//    the rest still checked.
//  - No timeouts: a slow machine takes longer instead of giving up on a declaration.
//  - Resumable: every finished project has its .tsbuildinfo; stop any time (Ctrl-C) and run
//    again, `tsc -b` skips what is up to date.
//  - The verdict: at the end, one `tsc -b proof/build` over everything (all up to date by
//    then, so only the reporting); its exit status is the result.
//
//   npm run verify [-- --jobs N] [--modules REGEX] [--big-heap MB]
import { existsSync, readFileSync, writeFileSync, mkdirSync } from "node:fs";
import { cpus, totalmem } from "node:os";
import { spawn, spawnSync } from "node:child_process";
import { dirname, join, relative } from "node:path";
import { fileURLToPath } from "node:url";
import { readPlan } from "./plan.mjs";

const REPO = join(dirname(fileURLToPath(import.meta.url)), "..");
const PROOF = join(REPO, "proof"), BUILD = join(PROOF, "build");
const args = process.argv.slice(2);
const opt = (f) => { const i = args.indexOf(f); return i >= 0 ? args.splice(i, 2)[1] : undefined; };
const ONLY = opt("--modules");
const run = (a) => { const r = spawnSync(process.execPath, a, { cwd: REPO, stdio: "inherit" }); if (r.status !== 0) process.exit(r.status ?? 1); };

// Memory this process may use: RAM, or less under a cgroup (container, systemd slice) limit.
let ramMB = Math.floor(totalmem() / 2 ** 20);
const limit = (f) => { try { const v = readFileSync(f, "utf8").trim(); if (/^\d+$/.test(v)) ramMB = Math.min(ramMB, Math.floor(Number(v) / 2 ** 20)); } catch {} };
try {
  for (const l of readFileSync("/proc/self/cgroup", "utf8").split("\n")) {
    const [, ctrl, path] = l.split(":");
    if (ctrl === "") for (let d = path; d && d !== "/"; d = dirname(d)) limit(join("/sys/fs/cgroup", d, "memory.max"));
    else if (ctrl?.split(",").includes("memory")) limit(join("/sys/fs/cgroup/memory", path, "memory.limit_in_bytes"));
  }
} catch {}
// The heavy pass's heap: 13 GB where memory allows (a margin over the 12 GB the plan measured
// every unit to fit), 12 GB on a 16 GB PC; --big-heap MB to choose.
const HEAP = 6000, BIG = Number(opt("--big-heap") ?? 13000), BIG_UNIT = 4000, reserve = (h) => h + 1000;
let budget = Math.floor(ramMB * 0.75) - 2000;
if (ramMB >= 15000) budget = Math.max(budget, reserve(12000) - 500); // a 16 GB PC: the 12 GB process runs alone
budget = Math.min(budget, ramMB - 1500);
const bigHeap = Math.min(BIG, budget - 500);
if (budget < reserve(HEAP)) { console.error(`${ramMB} MB of memory: too little (a group needs ${reserve(HEAP)} MB)`); process.exit(2); }
if (bigHeap < 12000) console.error(`warning: ${ramMB} MB of memory; some declarations need a 12 GB heap (a 16 GB PC), they will be reported as not fitting`);
const jobs = Math.max(1, Math.min(Number(opt("--jobs") ?? Infinity), cpus().length, Math.floor(budget / reserve(HEAP))));

// The projects (npm run inflate; incremental, so a no-op when they are up to date).
run(["tools/inflate.mjs", ...(ONLY ? ["--modules", ONLY] : [])]);

const manifest = JSON.parse(readFileSync(join(PROOF, "manifest.json"), "utf8")).modules;
const plan = readPlan(join(PROOF, "plan.tsv"));
const mods = Object.keys(manifest).sort().filter((m) => !ONLY || new RegExp(ONLY).test(m));
const modDir = (m) => join(BUILD, ...m.split("."));
// every unit project: { mod, name, cfg, decls, secs, big }
const units = new Map();
for (const m of mods) for (const r of plan.get(m)) {
  const cfg = join(modDir(m), `tsconfig.u${r.a}-${r.b}.json`);
  units.set(cfg, { mod: m, cfg, decls: r.b - r.a, secs: r.secs ?? 30, fresh: r.secs === undefined, big: (r.peak ?? 0) > BIG_UNIT });
}
const TOTAL = [...units.values()].reduce((s, u) => s + u.decls, 0);
const done = new Set(), failed = new Map(), tooBig = new Set();
const t0 = Date.now(), min = () => ((Date.now() - t0) / 60000).toFixed(1);
// Module projects built so far, from disk (their .tsbuildinfo): the first phase builds only
// these, and units (counted below) start after it.
const modsBuilt = () => mods.filter((m) => existsSync(join(BUILD, "_out", relative(REPO, modDir(m)), "mod.tsbuildinfo"))).length;
const progress = (extra = "") => {
  const d = [...done].reduce((s, c) => s + units.get(c).decls, 0);
  console.log(`[${min()} min] module projects built ${modsBuilt().toLocaleString("en-US")}/${mods.length.toLocaleString("en-US")}; verified ${d.toLocaleString("en-US")}/${TOTAL.toLocaleString("en-US")} declarations (${(100 * d / TOTAL).toFixed(1)}%); units ${done.size}/${units.size}, ${failed.size} failed${tooBig.size ? `, ${tooBig.size} too big` : ""}${extra}`);
};

/**
 * Build the given projects with one `tsc -b` process (heap MB). Returns the unit project it
 * was building when it died, or null when it ran to the end (with or without type errors).
 */
function build(name, cfgs, heap) {
  const sol = join(BUILD, "_verify", `${name}.json`);
  mkdirSync(dirname(sol), { recursive: true });
  writeFileSync(sol, JSON.stringify({ files: [], references: cfgs.map((c) => ({ path: relative(dirname(sol), c) })) }, null, 1));
  return new Promise((res) => {
    const p = spawn(join(REPO, "tools/tsc.sh"), ["-b", sol, "--verbose"], { env: { ...process.env, TSC_HEAP_MB: String(heap) } });
    let cur = null, buf = "", tail = [];
    const finish = () => { if (cur && units.has(cur) && !failed.has(cur)) done.add(cur); cur = null; };
    const line = (l) => {
      tail = [...tail.slice(-5), l];
      let r = l.match(/Building project '(.*)'\.\.\.$/);
      if (r) { finish(); cur = r[1]; return; }
      r = l.match(/Project '(.*)' is up to date/);
      if (r) { const c = join(REPO, r[1]); if (units.has(c)) done.add(c); return; }
      r = l.match(/^(.*?)\(\d+,\d+\): error TS\d+: (.*)$/);
      if (r && cur && units.has(cur)) { if (!failed.has(cur)) failed.set(cur, r[2].slice(0, 200)); console.log(`  FAILED ${relative(BUILD, cur)}: ${r[2].slice(0, 200)}`); }
    };
    const onData = (d) => { buf += d; const ls = buf.split("\n"); buf = ls.pop(); ls.forEach(line); };
    p.stdout.on("data", onData); p.stderr.on("data", onData);
    p.on("close", (code, sig) => {
      if (buf) line(buf);
      if (code === 3 || code === 4) { console.error(`${name}: tsc -b exited ${code} (invalid project or reference cycle)`); process.exit(1); }
      const crashed = sig || code > 4 || tail.some((l) => /heap out of memory|Aborted|signal/.test(l));
      if (crashed) { const c = cur; cur = null; res(c ?? "?"); } else { finish(); res(null); }
    });
  });
}

/** Build the groups of units, each by its own tsc -b process; units that crash go to `spill`. */
async function phase(label, groups, heap, spill, then) {
  let live = 0, k = 0;
  const max = Math.max(1, Math.min(jobs, Math.floor(budget / reserve(heap))));
  await new Promise((resolveAll) => {
    const next = () => {
      while (live < max && k < groups.length) {
        const g = groups[k++], id = `${label}${k}`; live++;
        (async () => {
          const skip = new Set();
          for (;;) {
            const cfgs = g.units.filter((u) => !skip.has(u.cfg)).map((u) => u.cfg);
            if (!cfgs.length) break;
            const c = await build(id, cfgs, heap);
            if (c === null) break;
            if (!units.has(c)) { console.log(`  ${id}: tsc died outside a unit (${c}), retrying`); continue; }
            console.log(`  ${relative(BUILD, c)}: needs more than a ${heap} MB heap, ${then}`);
            skip.add(c); spill(units.get(c));
          }
          live--; next(); if (live === 0 && k >= groups.length) resolveAll();
        })();
      }
      if (live === 0 && k >= groups.length) resolveAll();
    };
    next();
  });
}

/** Deal units into n groups of about equal measured time, units never measured first (each
 * group builds its units in list order). */
function deal(list, n) {
  const gs = Array.from({ length: n }, () => ({ units: [], t: 0 }));
  for (const u of [...list].sort((a, b) => (b.fresh - a.fresh) || (b.secs - a.secs))) {
    const g = gs.reduce((x, y) => (y.t < x.t ? y : x));
    g.units.push(u); g.t += u.secs;
  }
  return gs.filter((g) => g.units.length);
}

/** Build the module projects (what every unit references), modules dealt over the processes. */
async function modules() {
  const n = Math.max(1, Math.min(jobs, mods.length)), gs = Array.from({ length: n }, () => []);
  mods.forEach((m, i) => gs[i % n].push(join(modDir(m), "tsconfig.json")));
  await Promise.all(gs.filter((g) => g.length).map(async (g, k) => {
    for (const heap of [HEAP, bigHeap]) if ((await build(`m${k + 1}`, g, heap)) === null) return;
    console.error(`module projects ${g.map((c) => relative(BUILD, c)).join(" ")}: tsc -b died with a ${bigHeap} MB heap`); process.exit(1);
  }));
}

console.error(`verify: ${mods.length} modules, ${units.size} units; up to ${jobs} tsc -b processes with a ${HEAP} MB heap, then a ${bigHeap} MB heap for the heavy units, within ${budget} MB (${cpus().length} cores, ${ramMB} MB of memory); no timeouts`);
const ticker = setInterval(() => progress(), 5 * 60000);
const big = [], normal = [];
for (const u of units.values()) (u.big ? big : normal).push(u);
const bigMods = new Set(big.map((u) => u.mod));
// 0: the module projects; 1: the normal units (never-measured first)
await modules();
await phase("g", deal(normal, jobs), HEAP, (u) => { big.push(u); bigMods.add(u.mod); }, `moved to the heavy pass (${bigHeap} MB heap); not a failure`);
progress(" (after the normal pass)");
// 2: the heavy units, a 12 GB process at a time (two where the budget holds them), by module
const byMod = new Map(); for (const u of big) (byMod.get(u.mod) ?? byMod.set(u.mod, []).get(u.mod)).push(u);
await phase("big", [...byMod].map(([m, us]) => ({ units: us })), bigHeap, (u) => tooBig.add(u.cfg), "the largest heap here: left unchecked, reported at the end");
progress(" (after the heavy pass)");
clearInterval(ticker);
for (const c of tooBig) console.log(`  does not fit a ${bigHeap} MB heap: ${relative(BUILD, c)}`);
// 3: the verdict over everything (only coverage projects left to build): one tsc -b
const all = mods.filter((m) => !plan.get(m).some((r) => tooBig.has(join(modDir(m), `tsconfig.u${r.a}-${r.b}.json`))));
console.error(`verdict: tsc -b over ${ONLY ? `the ${all.length} selected modules` : "proof/build"}${all.length < mods.length ? ` (leaving out ${mods.length - all.length} modules with units that do not fit)` : ""}`);
const sol = ONLY || all.length < mods.length ? join(BUILD, "_verify", "verdict.json") : join(BUILD, "tsconfig.json");
if (sol !== join(BUILD, "tsconfig.json"))
  writeFileSync(sol, JSON.stringify({ files: [], references: [join(BUILD, "_kernel"), join(BUILD, "_names"), ...all.map((m) => join(modDir(m), "tsconfig.cover.json"))].map((p) => ({ path: relative(dirname(sol), p) })) }, null, 1));
const v = spawnSync(join(REPO, "tools/tsc.sh"), ["-b", sol], { stdio: "inherit", env: { ...process.env, TSC_HEAP_MB: String(bigHeap) } });
progress();
const ok = v.status === 0 && !tooBig.size;
console.log(ok ? `verified: tsc -b ${relative(REPO, sol)} exited 0 (every declaration of ${ONLY ? "the selected modules" : "the proof"} checked, coverage checked)` :
  `not verified: ${v.status !== 0 ? `tsc -b exited ${v.status}` : ""}${tooBig.size ? ` ${tooBig.size} units do not fit` : ""}`);
process.exit(ok ? 0 : 1);
