#!/usr/bin/env bash
# Routine verification includes all proofs. A full run also replays their compiled terms.
set -euo pipefail
cd "$(dirname "$0")/../../hits"
if (( $# > 1 )) || [[ $# == 1 && $1 != --build-only ]]; then
    echo "Usage: verify.sh [--build-only]" >&2
    exit 2
fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake build Hits replay
lake env lean -DwarningAsError=true Check.lean
lake env lean -DwarningAsError=true ../triple-hits/verification/Statements.lean
lake env lean -s 65536 --run RecoveryCheck.lean
lake exe replay

# The generators write relative to their working directory. Compare every
# subdivision without modifying any part of the proof under review.
out=$(mktemp -d)
trap 'rm -r -- "$out"' EXIT
mkdir "$out/Hits"
# The child shell expands these variables after Lake has set the toolchain.
# shellcheck disable=SC2016
lake env bash -euc '
    src=$PWD
    cd "$1"
    for name in Generate GenerateJoint GenerateShort; do
        lean -s 65536 --run "$src/$name.lean"
    done
' _ "$out"
for name in QCheck.lean Joint.lean ShortJoins.lean Joint; do
    diff -ru "Hits/$name" "$out/Hits/$name"
done

if [[ $# == 0 ]]; then
    lake env leanchecker -v Hits
fi
