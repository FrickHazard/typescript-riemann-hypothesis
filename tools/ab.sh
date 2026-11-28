#!/usr/bin/env bash
# tools/ab.sh A B MODULE [RANGE] [ROUNDS]: time two kernel checkouts on the same unit,
# alternately (A B A B ...), so machine noise hits both. A and B are checkouts of this repo
# (e.g. `git worktree add ../kB`, then `npm install` there); each checks MODULE with its own
# src/. RANGE is modcheck's A:B (declarations A..B-1). Prints wall time, peak RSS and exit
# code per run. Example:
#   tools/ab.sh . ../kB Mathlib.RingTheory.Flat.Equalizer 30:35
set -euo pipefail
A=$(cd "$1" && pwd); B=$(cd "$2" && pwd); M=$3; R=${4:-}; N=${5:-2}; HEAP=${HEAP:-5000}
ulimit -s unlimited 2>/dev/null || true
d=$(echo "$M" | tr . / | xargs dirname); cfg=tsconfig.$M${R:+.r${R/:/-}}.pruned.json
for k in "$A" "$B"; do (cd "$k" && node tools/modcheck.mjs proof "$M" ${R:+--range $R} --prune --no-run >/dev/null); done
for _ in $(seq "$N"); do for k in "$A" "$B"; do
  /usr/bin/time -f "$(basename "$k") $M $R: %e s, %M KB peak, exit %x" \
    node --stack-size=262144 --max-semi-space-size=64 --max-old-space-size="$HEAP" \
    "$k/node_modules/typescript/lib/_tsc.js" -p "$k/proof/check/$d/$cfg" 2>&1 | tail -1
done; done
