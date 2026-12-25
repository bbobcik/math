#!/usr/bin/env bash
# Run from any directory. The independent finite checks use only
# Python's standard library. Run cache.sh first for a fast clean build.
set -euo pipefail
cd "$(dirname "$0")/../../marked"
checks=../uniform-limits/verification
python3 -B "$checks/counts.py"
python3 -B "$checks/orders.py"
python3 -B "$checks/deductions.py"
python3 -B "$checks/coupling.py"

# Lake resolves imports in dependency order. A clean checkout must use
# the published commit of the third-party proof, including its internals.
lake build Marked Profile
test "$(git -C .lake/packages/CPrimeOriginal rev-parse HEAD)" = \
  abebb367e66a9bc160b644778bf053689e194212
cmp LICENSE-singletaps .lake/packages/CPrimeOriginal/LICENSE

# Elaborate the local sources strictly as well. Using one Lake environment
# keeps the strict pass independent of whether the build cache was warm.
lake env bash -eu -s <<'CHECK_SOURCES'
  for file in Marked/*.lean Marked.lean Profile/*.lean Profile.lean; do
    lean -DwarningAsError=true "$file"
  done
  # Prior uses only the pinned earlier proof. The other two consumers
  # independently restate the signed estimate and the tree conclusions.
  lean -DwarningAsError=true ../uniform-limits/verification/Prior.lean
  lean -DwarningAsError=true Check.lean
  lean -DwarningAsError=true ../uniform-limits/verification/Check.lean
CHECK_SOURCES

# Replay the complete imported environment in an empty kernel. In Lean
# 4.36 the non-fresh mode treats a name as a module prefix and can fail
# during import lookup. The fresh mode takes one root including imports.
LEAN_NUM_THREADS=1 lake env leanchecker -v --fresh Profile
