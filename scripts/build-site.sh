#!/bin/sh
# Builds the library and writes the comparison graph to site/graph.json, the list of what is left
# to do to site/open.json, and who added what to site/credits.json.
set -e
cd "$(dirname "$0")/.."
lake build
lake env lean scripts/Graph.lean > site/graph.json
echo "Wrote site/graph.json."
if command -v node >/dev/null 2>&1; then
  node scripts/open.mjs
  node scripts/credits.mjs
else
  echo "node was not found: site/open.json and site/credits.json were not written. The site works without them."
fi
