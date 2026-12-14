#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
while IFS= read -r -d '' source; do
  printf 'Checking %s\n' "$source"
  cp "$source" "$work/Check.lean"
  cat >> "$work/Check.lean" <<'LEAN'

open Lean in
run_cmd do
  let env ← getEnv
  for (n, ci) in env.constants.map₂.toList do
    if let .thmInfo _ := ci then
      let axs ← collectAxioms n
      for ax in axs do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {n}"
      logInfo m!"AUDIT {n} {axs}"
LEAN
  lake env lean "$work/Check.lean"
done < <(find Part* -type f -name '*.lean' -print0 | sort -z)
