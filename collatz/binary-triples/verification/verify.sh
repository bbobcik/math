#!/usr/bin/env bash
# Check the forward library from any directory. The pinned project
# provides Evertse's proof, including the Subspace Theorem it uses.
set -euo pipefail
cd "$(dirname "$0")/../../triples"
case "${1:-}" in
  ""|--build-only) ;;
  *) echo "Usage: $0 [--build-only]" >&2; exit 2 ;;
esac
lake build Triples
upstream=.lake/packages/SubspaceTheorems
test "$(git -C "$upstream" rev-parse HEAD)" = e345643c2531c6902c38d316c3490f5b55b182cc
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 5e0c4e5239cb0a2d86d68a884bf52cfd963fce22
cmp LICENSE-SubspaceTheorems "$upstream/LICENSE"

# Lake applies warningAsError to the library. Recheck both consumers.
lake env lean -DwarningAsError=true Check.lean
lake env lean -DwarningAsError=true ../binary-triples/verification/Check.lean

# Routine CI checks the proof terms during compilation. A release also
# replays them from the compiled modules in separate kernel environments.
if [[ ${1:-} == --build-only ]]; then exit 0; fi

# Replay imported arithmetic in an empty environment and all local modules
# against their imports. Limit parallelism for the large data declarations.
LEAN_NUM_THREADS=1 lake env leanchecker -v --fresh Triples.AgeBound
LEAN_NUM_THREADS=2 lake env leanchecker -v Triples
