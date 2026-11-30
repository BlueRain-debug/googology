#!/bin/sh
# 比較グラフを書き出し、site/ を Cloudflare にデプロイする。
# 事前に `npx wrangler login` でデプロイ先のアカウントにログインしておく。
set -e
cd "$(dirname "$0")/.."
./scripts/build-site.sh
npx wrangler deploy
