#!/usr/bin/env bash
# Optional mathlib cache. Keep the two pinned revisions in lake-manifest.json.
set -euo pipefail
cd "$(dirname "$0")/../../triples"
lake env true
lake exe cache get
