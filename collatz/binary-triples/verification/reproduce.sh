#!/usr/bin/env bash
# Generate a second source tree. No proof file in the checkout is written.
set -euo pipefail
cd "$(dirname "$0")"
source_dir="$(pwd)/../../triples/Triples"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work"/{binary-triples/verification,triples/Triples}
cp ./*.py "$work/binary-triples/verification/"
"${CXX:-c++}" -std=c++17 -O2 potentials.cpp -o "$work/potentials"
cd "$work/binary-triples/verification"
"$work/potentials" > "$work/rows"
python3 replay.py < "$work/rows"
python3 sieve.py > "$work/ranks"
grep -Fqx "  $(head -1 "$work/ranks")" "$source_dir/Sieve.lean"
python3 grid.py < "$work/rows"
python3 origins.py
python3 orbits.py
python3 small.py
cd "$work/triples/Triples"
for part in Graph Origin Small OriginData.lean OrbitData.lean; do
    diff -ru "$part" "$source_dir/$part"
done
echo 'All generated sources and packed ranks agree.'
