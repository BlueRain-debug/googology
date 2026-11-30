#!/bin/sh
# ライブラリをビルドし、比較グラフを site/graph.json に書き出す。
set -e
cd "$(dirname "$0")/.."
lake build
lake env lean scripts/Graph.lean > site/graph.json
echo "site/graph.json を書き出しました。"
