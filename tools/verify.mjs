#!/usr/bin/env node
// npm run verify: check the whole proof with tsc on this machine, sized to its cores and
// memory. Resumable: run it again after a stop and it continues where it left off.
// Progress: node tools/status.mjs proof. Extra arguments go to tools/checkall.mjs and
// override the defaults (e.g. npm run verify -- --jobs 2 --mem-budget 10000).
//
// Defaults: a memory budget of 75% of RAM, minus 2 GB for the rest of the system; up to one
// job per core and one per ~3 GB of budget (most units peak at 1-5 GB; heavier ones are
// measured and given room). A single declaration that runs out of memory is retried with a
// 12 GB heap (what one job gets on a 16 GB PC).
import { existsSync } from "node:fs";
import { cpus, totalmem } from "node:os";
import { spawnSync } from "node:child_process";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const REPO = join(dirname(fileURLToPath(import.meta.url)), "..");
const run = (args) => { const r = spawnSync(process.execPath, args, { cwd: REPO, stdio: "inherit" }); if (r.status !== 0) process.exit(r.status ?? 1); };

const ramMB = Math.floor(totalmem() / 2 ** 20);
const budget = Math.max(6000, Math.floor(ramMB * 0.75) - 2000);
const bigHeap = Math.min(12000, budget - 1000);
const jobs = Math.max(1, Math.min(cpus().length, Math.floor(budget / 3000)));
if (ramMB < 15000) console.error(`warning: ${ramMB} MB of RAM; some declarations need a 12 GB heap (16 GB of RAM)`);

// The pruned environments need the reference table (generated, not in git).
if (!existsSync(join(REPO, "proof", "apirefs.tsv"))) {
  console.error("generating proof/apirefs.tsv (once, a few minutes)");
  run(["--max-old-space-size=8000", "tools/apirefs.mjs", "proof"]);
}
const defaults = { "--jobs": jobs, "--mem-budget": budget, "--start-mb": 2500, "--heap": 5000, "--big-heap": bigHeap,
  "--timeout": 900, "--single-timeout": 3600, "--chunk": 20, "--light-chunk": 60, "--light-mb": 3500 };
const extra = process.argv.slice(2);
const args = ["tools/checkall.mjs", "proof", "--prune", ...extra];
for (const [k, v] of Object.entries(defaults)) if (!extra.includes(k)) args.push(k, String(v));
console.error(`verify: ${jobs} jobs within ${budget} MB (${cpus().length} cores, ${ramMB} MB RAM)`);
run(args);
