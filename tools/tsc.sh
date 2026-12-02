#!/usr/bin/env bash
# Run the patched TypeScript compiler with room to recurse: an unlimited OS stack so that
# V8's large --stack-size is real (otherwise deep recursion segfaults), and a large heap
# (12 GB, what one process gets on a 16 GB PC and what every unit of the proof fits; override
# with TSC_HEAP_MB).
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
tsc="$here/node_modules/typescript/lib/_tsc.js"
if ! head -1 "$tsc" | grep -q "limits lifted"; then
  node "$here/tools/patch-typescript.mjs"
fi
# macOS caps the main thread's stack (and has no GNU time): run tsc in a worker thread with
# a stack of its own size instead (tools/tscw.mjs; always reports peak memory).
if [ "$(uname)" = Darwin ]; then
  exec node "$here/tools/tscw.mjs" "$@"
fi
ulimit -s unlimited
# A larger young generation: fewer scavenges for the kernel's allocation-heavy work (~4%).
# TSC_PEAK=1: report the peak resident memory at exit ("tsc peak RSS: N KB", stderr).
if [ "${TSC_PEAK:-}" = 1 ]; then
  exec /usr/bin/time -f "tsc peak RSS: %M KB" node --stack-size=262144 --max-semi-space-size=64 --max-old-space-size="${TSC_HEAP_MB:-12000}" "$tsc" "$@"
fi
exec node --stack-size=262144 --max-semi-space-size=64 --max-old-space-size="${TSC_HEAP_MB:-12000}" "$tsc" "$@"
