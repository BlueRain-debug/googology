#!/bin/sh
# Says what the check of a pull request will say about your work, before you send it: proof only,
# needs a person, or not accepted as it is. scripts/verdict.mjs has the rules.
#
#   ./scripts/verdict.sh [base]        base is origin/main unless you name another
#
# It compares your checkout with the graph that https://googology.org shows. If main has moved
# since the site was last published, the check of the pull request can say something else; that
# one compares with main itself.
set -e
cd "$(dirname "$0")/.."
base=${1:-origin/main}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake build
lake env lean scripts/Graph.lean > "$tmp/head.json"
curl -fsS https://googology.org/graph.json > "$tmp/base.json"
{ git diff --name-only "$base"...HEAD; git diff --name-only HEAD; git ls-files --others --exclude-standard; } | sort -u > "$tmp/changed.txt"
git show "$base:site/wanted.json" > "$tmp/wanted.json"
node scripts/verdict.mjs --base "$tmp/base.json" --head "$tmp/head.json" --files "$tmp/changed.txt" --wanted "$tmp/wanted.json"
