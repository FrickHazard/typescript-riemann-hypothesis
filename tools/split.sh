#!/usr/bin/env bash
# Re-export the modules of tools/split-targets.tsv with their heavy theorems split into
# auxiliary theorems (tools/SplitExport.lean), then regenerate their TypeScript:
#
#   tools/split.sh NDJSON_DIR PROOF_DIR LEAN_PROJECT LEAN4EXPORT
#
# NDJSON_DIR is the full export (tools/ModExport.lean); its files for the split modules are
# replaced (the originals are kept as <Module>.ndjson.orig). Each module's declaration list
# is read from the original export, so the re-export contains exactly those declarations plus
# the auxiliary theorems. LEAN4EXPORT is the lean4export checkout with SplitExport.lean copied
# in and built as `splitexport` (like modexport, see README). Replacement proofs (tools/alt) are
# compiled first. Then modts, names and apirefs.
set -euo pipefail
ND=$(cd "$1" && pwd); PROOF=$(cd "$2" && pwd); LP_DIR=$(cd "$3" && pwd); LX=$(cd "$4" && pwd)
HERE=$(cd "$(dirname "$0")" && pwd)
# replacement proofs (tools/alt: the same statements, proved cheaply for the TypeScript kernel),
# compiled against the proof's Lean project
ALT=$(mktemp -d)
(cd "$HERE/alt" && find . -name '*.lean') | while read -r f; do
  m=${f#./}; mkdir -p "$ALT/$(dirname "$m")"
  (cd "$LP_DIR" && lake env lean --root="$HERE/alt" "$HERE/alt/$m" -o "$ALT/${m%.lean}.olean")
done
LEAN_PATH="$(cd "$LP_DIR" && lake env printenv LEAN_PATH):$LX/.lake/build/lib/lean:$ALT"; export LEAN_PATH
grep -v '^#' "$HERE/split-targets.tsv" | while IFS=$'\t' read -r mod min thms; do
  orig="$ND/$mod.ndjson.orig"; [ -e "$orig" ] || mv "$ND/$mod.ndjson" "$orig"
  names=$(mktemp)
  # the module's declarations, as tools/modts.mjs reads them (declNames)
  node -e '
    const names = new Map([[0, ""]]), out = [];
    for (const line of require("fs").readFileSync(process.argv[1], "utf8").split("\n")) {
      if (!line || (!line.startsWith("{\"in\"") && (line.includes("\"ie\":") || line.includes("\"il\":")))) continue;
      const o = JSON.parse(line);
      if (o.in !== undefined) { const v = o.str ?? o.num, p = names.get(v.pre); names.set(o.in, (p ? p + "." : "") + (o.str ? v.str : String(v.i))); }
      else if (o.inductive) { for (const x of [...o.inductive.types, ...o.inductive.ctors, ...o.inductive.recs]) out.push(names.get(x.name)); }
      else for (const k of ["def", "thm", "axiom", "opaque", "quot"]) if (o[k]) out.push(names.get(o[k].name));
    }
    console.log(out.join("\n"));' "$orig" > "$names"
  # shellcheck disable=SC2086
  (cd "$LP_DIR" && "$LX/.lake/build/bin/splitexport" "$mod" "$names" "$ND/$mod.ndjson.tmp" "$min" $thms)
  mv "$ND/$mod.ndjson.tmp" "$ND/$mod.ndjson"; rm -f "$names"
done
node --max-old-space-size=6000 "$HERE/modts.mjs" "$ND" "$PROOF"
node --max-old-space-size=8000 "$HERE/names.mjs" "$PROOF"
node --max-old-space-size=8000 "$HERE/apirefs.mjs" "$PROOF"
node --stack-size=65000 "$HERE/splitorder.mjs" "$PROOF"
