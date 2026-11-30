#!/bin/sh
# Builds the library and writes the comparison graph to site/graph.json.
set -e
cd "$(dirname "$0")/.."
lake build
lake env lean scripts/Graph.lean > site/graph.json
echo "Wrote site/graph.json."
