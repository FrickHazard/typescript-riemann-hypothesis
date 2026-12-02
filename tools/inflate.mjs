#!/usr/bin/env node
// npm run inflate: expand the committed proof into the tsc -b projects that check it.
//
// The repo holds the proof compactly (proof/ts, one file per Lean module). This writes
// proof/build/ (about 14 GB): for each module, a project for its declarations with a pruned
// copy of exactly the declarations it can reach (env.ts), one small project per unit of
// proof/plan.tsv, and a cover project checking every declaration is in some unit. After it,
// `tools/tsc.sh -b proof/build` checks the whole proof (npm run verify does so in parallel).
// Incremental: rerun after the proof changes and only what changed is rewritten.
//
//   npm run inflate [-- --modules REGEX] [--jobs N]
import { createHash } from "node:crypto";
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { spawnSync } from "node:child_process";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const REPO = join(dirname(fileURLToPath(import.meta.url)), "..");
const PROOF = join(REPO, "proof");
const run = (a) => { const r = spawnSync(process.execPath, a, { cwd: REPO, stdio: "inherit" }); if (r.status !== 0) process.exit(r.status ?? 1); };

// The pruned environments need the reference table (generated, not in git), for this edition.
const refs = join(PROOF, "apirefs.tsv"), stamp = refs + ".manifest-sha1";
const manSha = createHash("sha1").update(readFileSync(join(PROOF, "manifest.json"))).digest("hex");
if (!existsSync(refs) || !existsSync(stamp) || readFileSync(stamp, "utf8").trim() !== manSha) {
  console.error("inflate: generating proof/apirefs.tsv for this edition of the proof (a few minutes)");
  run(["--max-old-space-size=8000", "tools/apirefs.mjs", "proof"]);
  writeFileSync(stamp, manSha + "\n");
}
console.error("inflate: writing the tsc -b projects (proof/build/, only what changed)");
run(["tools/projects.mjs", "proof", ...process.argv.slice(2)]);
