#!/bin/sh
# Export each accepted mathematical revision with its own Lean sources. Reuse the
# pinned dependencies and cache completed exports without touching the working tree.
set -eu
cd "$(dirname "$0")/.."
root=$(pwd)
cache="$root/.lake/credit-history/graphs"
mkdir -p "$cache"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
work="$tmp/replay"
mkdir -p "$work/.lake"
pins=
for rev in $(git rev-list --first-parent --reverse HEAD -- Googology Googology.lean lean-toolchain lake-manifest.json lakefile.toml scripts/Graph.lean); do
  if [ ! -s "$cache/$rev.json" ]; then
    if node -e 'process.exit(require("./site/graph.json").revision === process.argv[1] ? 0 : 1)' "$rev"; then
      cp site/graph.json "$tmp/graph"
    else
      git archive --output="$tmp/source.tar" "$rev" -- Googology Googology.lean lean-toolchain lake-manifest.json lakefile.toml scripts/Graph.lean
      rm -rf "$work/Googology"
      tar -xf "$tmp/source.tar" -C "$work"
      lock=$(git rev-parse "$rev:lake-manifest.json" "$rev:lean-toolchain")
      if [ "$pins" != "$lock" ]; then
        rm -rf "$work/.lake/packages" "$work/.lake/build"
        if cmp -s "$work/lake-manifest.json" lake-manifest.json && cmp -s "$work/lean-toolchain" lean-toolchain; then
          ln -s "$root/.lake/packages" "$work/.lake/packages"
        else
          (cd "$work" && lake exe cache get) >&2
        fi
        pins=$lock
      fi
      echo "Replaying proof register at $rev" >&2
      (cd "$work" && lake build >&2 && lake env lean scripts/Graph.lean) > "$tmp/graph"
    fi
    # Some early exports precede the revision field. Keep only inputs to the credit calculation.
    node --input-type=module - "$tmp/graph" "$cache/$rev.json" "$rev" <<'JS'
import { readFileSync, writeFileSync, renameSync } from "node:fs";
const [input, out, revision] = process.argv.slice(2);
const { nodes, heads, edges, derived, contradictions } = JSON.parse(readFileSync(input, "utf8"));
const allowed = new Set(["propext", "Classical.choice", "Quot.sound"]);
if (contradictions.length || edges.some(e => e.status === "nonstandard" ||
    (e.status === "proved" && (e.axioms || []).some(a => !allowed.has(a))))) throw new Error("Invalid historical graph at " + revision);
const compact = list => list.map(({ code, doc, ...entry }) => entry);
const pending = out + "." + process.pid;
writeFileSync(pending, JSON.stringify({ revision, nodes, heads: compact(heads), edges: compact(edges), derived }));
renameSync(pending, out);
JS
  fi
  echo "$rev"
done
