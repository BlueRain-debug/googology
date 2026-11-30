#!/bin/sh
# Build the verified graph and the two indexes served alongside it.
set -eu
cd "$(dirname "$0")/.."

# An uncommitted checkout can be previewed, but cannot cite a commit for its contents.
source_revision() {
  if git rev-parse --verify HEAD >/dev/null 2>&1 && [ -z "$(git status --porcelain)" ]; then
    git rev-parse HEAD
  fi
}
revision=$(source_revision)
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
if command -v node >/dev/null 2>&1; then
  node scripts/open.mjs
  node scripts/credits.mjs
  node --test scripts/*.test.mjs
else
  echo "Install Node to generate the task and credit indexes and run the site tests."
fi
if [ -n "$revision" ] && [ "$(source_revision)" != "$revision" ]; then
  echo "The source changed while generating the indexes. Run the build again." >&2
  exit 1
fi
