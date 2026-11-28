// Write a file atomically (a temporary file renamed over it), and only if its content
// changes: generated check files are shared by parallel jobs (all ranges of a module use one
// <Module>.env.ts), and a tsc starting while another job rewrites one must never read a
// partly written file.
import { readFileSync, writeFileSync, renameSync, existsSync } from "node:fs";

export function writeAtomic(file, text) {
  if (existsSync(file)) { try { if (readFileSync(file, "utf8") === text) return; } catch {} }
  const tmp = `${file}.tmp${process.pid}`;
  writeFileSync(tmp, text);
  renameSync(tmp, file);
}
