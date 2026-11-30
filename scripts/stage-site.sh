#!/bin/sh
# Assemble an immutable release from the Git tree and the three matching indexes.
set -eu
cd "$(dirname "$0")/.."
revision=$1
destination=$2
mkdir "$destination"
archive="$destination/tracked.tar"
git archive --output="$archive" "$revision" -- site wrangler.jsonc
tar -xf "$archive" -C "$destination"
rm "$archive"
node --input-type=module - "$revision" "$destination" <<'JS'
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";

const [revision, destination] = process.argv.slice(2);
for (const name of ["graph.json", "open.json", "credits.json"]) {
  const data = readFileSync(join("site", name));
  if (!/^[0-9a-f]{40}$/.test(revision) || JSON.parse(data).revision !== revision) {
    throw new Error(`${name} was not built from ${revision}. Rebuild the committed source.`);
  }
  writeFileSync(join(destination, "site", name), data);
}
JS
