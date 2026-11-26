#!/usr/bin/env bash
# Kernel benchmark on fixed declarations of proof/ (each its own tsc run, 3 at a time).
#   tools/bench.sh [quick|big|all]
cd "$(dirname "$0")/.."
quick="Init.Data.Fin.Fold:0 Init.Data.Fin.Fold:4 Init.Data.Fin.Fold:5 Init.Control.Lawful.Basic:5 Mathlib.Order.GameAdd:4"
big="Mathlib.Order.GameAdd:5 Init.Data.Fin.Fold:9"
case "${1:-quick}" in quick) set=$quick;; big) set=$big;; all) set="$quick $big";; esac
for x in $set; do echo "${x%%:*} ${x##*:}"; done | xargs -P 3 -L 1 sh -c '
  r=$(TSC_HEAP_MB=6000 timeout 1800 node tools/modcheck.mjs proof $0 --only $1 2>&1 | grep -E "tsc:|^    " | tr "\n" " ")
  echo "$0:$1 $r"' | sort | tee /dev/stderr | awk '{for(i=1;i<=NF;i++) if($i=="in") {t=$(i+1); sub("s","",t); s+=t}} /FAILED/ {f++} END {printf "TOTAL %.1fs, failed %d\n", s, f}'
