#!/usr/bin/env bash
# Resolve the pinned dependencies before reading their import lists.
# This is an optional shortcut for the mathlib build. All local proofs
# and the entire C′ proof are still compiled from source by verify.sh.
set -euo pipefail
cd "$(dirname "$0")/../../marked"
lake env true
source_dir=.lake/packages/CPrimeOriginal/cprime
mapfile -t modules < <(
  awk '/^(public )?import Mathlib\./ {print $NF}' \
    "$source_dir"/*.lean "$source_dir"/Ternary/*.lean \
    ./*.lean Marked/*.lean Profile/*.lean | sort -u
)
test "${#modules[@]}" -gt 0
lake exe cache get "${modules[@]}"
