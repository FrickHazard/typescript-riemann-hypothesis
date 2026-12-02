#!/usr/bin/env node
// Run the patched tsc in a worker thread with a large stack, then print its peak memory.
//   node tools/tscw.mjs [tsc arguments...]      env: TSC_HEAP_MB (default 12000), TSC_STACK_MB (256)
// The kernel recurses deeply. On Linux, tools/tsc.sh gives the main thread room with
// `ulimit -s unlimited` + node --stack-size; macOS caps the main thread's stack (64 MB) and
// has no GNU time, so there the check runs here instead: a worker thread gets a stack of
// its own size (resourceLimits.stackSizeMb), and peak RSS comes from process.resourceUsage().
// Same tsc, same arguments, same exit code; output ends with "tsc peak RSS: N KB".
import { Worker } from "node:worker_threads";
import { createRequire } from "node:module";

const tsc = createRequire(import.meta.url).resolve("typescript/lib/_tsc.js");
const heap = Number(process.env.TSC_HEAP_MB || 12000), stack = Number(process.env.TSC_STACK_MB || 256);
const w = new Worker(tsc, {
  argv: process.argv.slice(2),
  resourceLimits: { stackSizeMb: stack, maxOldGenerationSizeMb: heap, maxYoungGenerationSizeMb: 192 },
});
w.on("error", (e) => { console.error(String(e?.stack ?? e)); finish(e?.code === "ERR_WORKER_OUT_OF_MEMORY" ? 134 : 1); });
w.on("exit", (code) => finish(code));
let done = false;
function finish(code) {
  if (done) return; done = true;
  console.log(`tsc peak RSS: ${process.resourceUsage().maxRSS} KB`);
  process.exitCode = code;
}
