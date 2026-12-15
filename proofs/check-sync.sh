#!/usr/bin/env bash
# Most of what the Lean proofs reason about is generated from the verifier's
# Yul (yul2lean.py, model.txt). What isn't yet is the memory layout: the
# writes Memory.lean, Adrs.lean and Trees.lean restate by hand, as windows of
# bytes at fixed addresses. This fails unless every line they restate
# (modelled-lines.txt) is still in src/SlhDsaSha2_128sVerifier.yul verbatim:
# a change to one must come with a change to its proof and to the list.
set -euo pipefail
cd "$(dirname "$0")"
src=../src/SlhDsaSha2_128sVerifier.yul
status=0
while IFS= read -r line; do
  [ -n "$line" ] || continue
  if ! grep -qF -- "$line" "$src"; then
    echo "restated in the proofs but not in $src: $line" >&2
    status=1
  fi
done < modelled-lines.txt
[ "$status" = 0 ] && echo "every line the proofs restate by hand is in $src"
exit "$status"
