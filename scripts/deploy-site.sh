#!/bin/sh
# Writes the comparison graph and deploys site/ to Cloudflare.
# Log in to the target account with `npx wrangler login` first.
set -e
cd "$(dirname "$0")/.."
./scripts/build-site.sh
npx wrangler deploy
