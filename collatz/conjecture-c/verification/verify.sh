#!/usr/bin/env bash
# Run from any directory. Build only the library imported by the public check.
set -euo pipefail
cd "$(dirname "$0")/../../formal"
checks=../conjecture-c/verification
python3 -B "$checks/inverse_trees.py"
lake build Collatz
lake env lean -DwarningAsError=true "$checks/Check.lean"

# Replay every compiled module under the Collatz prefix. One worker bounds
# memory usage when loading mathlib for many distinct import environments.
LEAN_NUM_THREADS=1 lake env leanchecker -v Collatz
