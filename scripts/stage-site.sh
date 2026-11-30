#!/bin/sh
# Assemble an immutable release from the Git tree and the three matching indexes.
set -eu
cd "$(dirname "$0")/.."
revision=$1
destination=$2
indexes=${3:-site}
source_dir=$(mktemp -d)
trap 'rm -rf "$source_dir"' EXIT
archive="$source_dir/tracked.tar"
git archive --output="$archive" "$revision" -- site wrangler.jsonc
tar -xf "$archive" -C "$source_dir"
rm "$archive"
node --input-type=module - "$revision" "$source_dir" "$indexes" <<'JS'
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";

const [revision, destination, indexes] = process.argv.slice(2);
for (const name of ["graph.json", "open.json", "credits.json"]) {
  const data = readFileSync(join(indexes, name));
  if (!/^[0-9a-f]{40}$/.test(revision) || JSON.parse(data).revision !== revision) {
    throw new Error(`${name} was not built from ${revision}. Rebuild the committed source.`);
  }
  writeFileSync(join(destination, "site", name), data);
}
JS
(
  cd "$source_dir/site"
  npm ci --no-audit --no-fund
  npm run build
)
mkdir "$destination"
mkdir -p "$destination/site/dist"
mv "$source_dir/site/dist/client" "$destination/site/dist/client"
mv "$source_dir/wrangler.jsonc" "$destination/wrangler.jsonc"
