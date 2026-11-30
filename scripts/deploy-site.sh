#!/bin/sh
# Build a citable version, publish it, and check which revision the public domain serves.
set -eu
cd "$(dirname "$0")/.."
./scripts/build-site.sh
revision=$(git rev-parse HEAD)
staging=$(mktemp -d)
trap 'rm -rf "$staging"' EXIT
./scripts/stage-site.sh "$revision" "$staging/release"
if [ "$(git ls-remote --exit-code origin refs/heads/main | cut -f1)" != "$revision" ]; then
  echo "The built commit differs from origin/main. Check the revision before publishing." >&2
  exit 1
fi
npx --yes wrangler@4 deploy --config "$staging/release/wrangler.jsonc"
node scripts/verify-site.mjs "$revision"
