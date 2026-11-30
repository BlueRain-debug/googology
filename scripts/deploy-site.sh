#!/bin/sh
# Build a citable version, publish it, and check which revision the public domain serves.
set -eu
cd "$(dirname "$0")/.."
revision=$(git rev-parse HEAD)
staging=$(mktemp -d)
trap 'rm -rf "$staging"' EXIT
case "${1:-}" in
  --timestamped)
    VITE_PROOF_ARCHIVE=timestamped ./scripts/build-site.sh "$staging/release"
    node scripts/timestamp-edition.mjs "$revision" "$staging"
    ;;
  "")
    ./scripts/check.sh
    tag="proofs-$revision"
    gh release download "$tag" --repo yhay81/googology --dir "$staging" \
      --pattern proof-register.tar.gz --pattern proof-register.sigstore.json
    gh attestation verify "$staging/proof-register.tar.gz" --repo yhay81/googology \
      --bundle "$staging/proof-register.sigstore.json" --source-digest "$revision" \
      --signer-workflow yhay81/googology/.github/workflows/deploy.yml
    tar -xzf "$staging/proof-register.tar.gz" -C "$staging" site/graph.json site/open.json site/credits.json
    ./scripts/stage-site.sh "$revision" "$staging/release" "$staging/site"
    ;;
  *) echo "Usage: $0 [--timestamped]" >&2; exit 2 ;;
esac
if [ "$(git ls-remote --exit-code origin refs/heads/main | cut -f1)" != "$revision" ]; then
  echo "The built commit differs from origin/main. Check the revision before publishing." >&2
  exit 1
fi
npx --yes wrangler@4 deploy --config "$staging/release/wrangler.jsonc"
node scripts/verify-site.mjs "$revision"
