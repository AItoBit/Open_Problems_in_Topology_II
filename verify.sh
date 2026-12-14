#!/usr/bin/env bash
set -euo pipefail
# Resolve the Lake environment once for a multi-file run.
if [[ "${1-}" != "--lake-env" ]]; then
  cd "$(dirname "$0")"
  exec lake env bash ./verify.sh --lake-env "$@"
fi
shift
if [[ $# == 0 ]]; then
  set -- Part*
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
count=0
find "$@" -type f -name '*.lean' -print0 | sort -z > "$work/sources"
while IFS= read -r -d '' source; do
  printf 'Checking %s\n' "$source"
  cp "$source" "$work/Check.lean"
  cat >> "$work/Check.lean" <<'LEAN'

open Lean in
run_cmd do
  let env ← getEnv
  let mut found := false
  for (n, ci) in env.constants.map₂.toList do
    if let .thmInfo _ := ci then
      found := true
      let axs ← collectAxioms n
      for ax in axs do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {n}"
      logInfo m!"AUDIT {n} {axs}"
  unless found do
    throwError "No local theorem declarations to check"
LEAN
  lean "$work/Check.lean"
  count=$((count + 1))
done < "$work/sources"
if (( count == 0 )); then
  echo 'No Lean source files found' >&2
  exit 1
fi
printf 'Verified %s Lean files.\n' "$count"
