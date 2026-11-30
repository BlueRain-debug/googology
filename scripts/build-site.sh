#!/bin/sh
# Build the graph, indexes and Void site. An optional directory receives a committed release.
set -eu
cd "$(dirname "$0")/.."

# An uncommitted checkout can be previewed, but cannot cite a commit for its contents.
source_revision() {
  if git rev-parse --verify HEAD >/dev/null 2>&1 && [ -z "$(git status --porcelain)" ]; then
    git rev-parse HEAD
  fi
}
revision=$(source_revision)
if [ "$#" -gt 0 ] && [ -z "$revision" ]; then
  echo "A release needs a clean checkout so its pages can cite the source commit." >&2
  exit 1
fi
./scripts/check.sh
graph=$(mktemp)
trap 'rm -f "$graph"' EXIT
GOOGOLOGY_REVISION="$revision" lake env lean scripts/Graph.lean > "$graph"
if [ "$(source_revision)" != "$revision" ]; then
  echo "The source changed during the build. Run the build again." >&2
  exit 1
fi
chmod 644 "$graph"
mv "$graph" site/graph.json
echo "Wrote site/graph.json."
node scripts/open.mjs
node scripts/credits.mjs
node --test scripts/*.test.mjs
if [ "$#" -gt 0 ]; then
  ./scripts/stage-site.sh "$revision" "$1"
else
  npm --prefix site ci --no-audit --no-fund
  npm --prefix site run build
fi
if [ -n "$revision" ] && [ "$(source_revision)" != "$revision" ]; then
  echo "The source changed while generating the indexes. Run the build again." >&2
  exit 1
fi
