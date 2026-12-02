#!/usr/bin/env node
// npm run verify:checkall: check the whole proof with tools/checkall.mjs (one tsc process per
// unit, units chosen at run time; the previous `npm run verify`). The defaults are chosen
// to always finish, not to be fast:
//
//  - Memory: every job counts with its full heap (+500 MB), never with an estimate, so the
//    running jobs together stay within the budget (75% of the memory this process may use,
//    RAM or a cgroup limit, minus 2 GB; at least one 12 GB job's worth on a 16 GB PC). A job
//    whose processes still outgrow it is requeued (no verdict recorded).
//  - No timeouts: a slow machine takes longer instead of giving up on a declaration.
//  - Out of memory: a unit is split down to single declarations; a single declaration gets
//    a 12 GB heap (what one job gets on a 16 GB PC), run alone if the budget only fits one,
//    then Lean's cheaper conversion strategy (--cheap-proj, sound either way). What still
//    does not fit is reported (tools/status.mjs: open failures), not retried forever.
//  - Resumable: every unit's verdict is appended to proof/results.k<kernel>.tsv as it
//    finishes. Stop it any time (Ctrl-C) and run it again: it continues with what is not
//    yet verified. Progress: node tools/status.mjs proof.
//
// Extra arguments go to tools/checkall.mjs and override these defaults (faster settings:
// e.g. npm run verify -- --start-mb 2500 --timeout 900 --single-timeout 3600).
import { createHash } from "node:crypto";
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { cpus, totalmem } from "node:os";
import { spawnSync } from "node:child_process";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const REPO = join(dirname(fileURLToPath(import.meta.url)), "..");
const PROOF = join(REPO, "proof");
const run = (args) => { const r = spawnSync(process.execPath, args, { cwd: REPO, stdio: "inherit" }); if (r.status !== 0) process.exit(r.status ?? 1); };

// Memory this process may use: RAM, or less under a cgroup (container, systemd slice) limit.
// (cgroup v2: the smallest memory.max of this process's cgroup and its parents; v1: the
// memory controller's limit.)
let ramMB = Math.floor(totalmem() / 2 ** 20);
const limit = (f) => { try { const v = readFileSync(f, "utf8").trim(); if (/^\d+$/.test(v)) ramMB = Math.min(ramMB, Math.floor(Number(v) / 2 ** 20)); } catch {} };
try {
  for (const l of readFileSync("/proc/self/cgroup", "utf8").split("\n")) {
    const [, ctrl, path] = l.split(":");
    if (ctrl === "") for (let d = path; d && d !== "/"; d = dirname(d)) limit(join("/sys/fs/cgroup", d, "memory.max"));
    else if (ctrl?.split(",").includes("memory")) limit(join("/sys/fs/cgroup/memory", path, "memory.limit_in_bytes"));
  }
} catch {}
const HEAP = 5000, BIG = 12000, reserve = (h) => h + 500;
let budget = Math.floor(ramMB * 0.75) - 2000;
if (ramMB >= 15000) budget = Math.max(budget, reserve(BIG)); // a 16 GB PC: the 12 GB job runs alone
budget = Math.min(budget, ramMB - 1500);
if (budget < reserve(HEAP)) { console.error(`${ramMB} MB of memory: too little (a unit needs ${reserve(HEAP)} MB)`); process.exit(2); }
const bigHeap = Math.min(BIG, budget - 500);
if (bigHeap < BIG) console.error(`warning: ${ramMB} MB of memory; some declarations need a 12 GB heap (a 16 GB PC), they will be reported as not fitting`);
const jobs = Math.max(1, Math.min(cpus().length, Math.floor(budget / reserve(HEAP))));

// The pruned environments need the reference table (generated, not in git), for this
// edition of the proof: regenerated when the manifest changed since (e.g. after a pull).
const refs = join(PROOF, "apirefs.tsv"), stamp = refs + ".manifest-sha1";
const manSha = createHash("sha1").update(readFileSync(join(PROOF, "manifest.json"))).digest("hex");
if (!existsSync(refs) || !existsSync(stamp) || readFileSync(stamp, "utf8").trim() !== manSha) {
  console.error("generating proof/apirefs.tsv for this edition of the proof (a few minutes)");
  run(["--max-old-space-size=8000", "tools/apirefs.mjs", "proof"]);
  writeFileSync(stamp, manSha + "\n");
}
const defaults = { "--jobs": jobs, "--mem-budget": budget, "--heap": HEAP, "--big-heap": bigHeap,
  "--timeout": 0, "--single-timeout": 0, "--chunk": 20, "--light-chunk": 60, "--light-mb": 3500,
  // size-aware packing (term sizes from proof/ts): large declarations run alone, very large
  // ones start with the big heap instead of first running out of memory with the normal one
  "--dag-max": 60000, "--dag-alone": 20000, "--dag-big": 60000 };
const extra = process.argv.slice(2);
const args = ["tools/checkall.mjs", "proof", "--prune", ...extra];
for (const [k, v] of Object.entries(defaults)) if (!extra.includes(k)) args.push(k, String(v));
console.error(`verify: up to ${jobs} jobs within ${budget} MB (${cpus().length} cores, ${ramMB} MB of memory), heap ${HEAP} MB, big heap ${bigHeap} MB, no timeouts`);
run(args);
// the summary of this kernel's results (status.mjs alone shows the newest file)
const kernel = spawnSync("git", ["-C", REPO, "rev-parse", "--short=12", "HEAD:src"], { encoding: "utf8" }).stdout.trim();
run(["tools/status.mjs", "proof", join(PROOF, `results.k${kernel}.tsv`)]);
