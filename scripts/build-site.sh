#!/bin/sh
# Builds the library and writes the comparison graph to site/graph.json, and the list of open
# comparisons to site/open.json.
set -e
cd "$(dirname "$0")/.."
lake build
lake env lean scripts/Graph.lean > site/graph.json
echo "Wrote site/graph.json."
if command -v node >/dev/null 2>&1; then
  node scripts/open.mjs
else
  echo "node was not found: site/open.json was not written. The site works without it."
fi
