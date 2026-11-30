# googology

巨大数の定義と比較を Lean 4 で形式化し、証明済みの比較を「比較グラフ」として機械で読める形に書き出すライブラリ。

## 考え方

- **頂点**は数(`Num = ℕ∞`)と関数(`Fn = ℕ → ℕ∞`)。数を `ℕ∞` に置くので、有限性の証明を待たずに定義でき、有限であること(`≠ ⊤`)は別の定理になる。
- **辺**は型の決まった定理だけ。数どうしは `≤`、`<`、`=`。関数どうしは `Fn.LeFrom N f g`(`N` 以降の各点で `f n ≤ g n`)と `Fn.LeAffine N a b f g`(`f n ≤ g (a * n + b)`)。関数ひとつについては `Monotone f` と `StrictMono f`。
- **状態**は 2 つ。証明が `sorry` に依存しない辺は「証明済み」、依存する辺は「文献主張」。

## 構成

| 場所 | 中身 |
|---|---|
| `Googology/Graph` | 頂点と辺の型、登録用の属性、書き出し |
| `Googology/Notation` | 表記の定義と補題(矢印表記、多角形表記) |
| `Googology/Catalog` | 頂点と証明済みの辺 |
| `Googology/Claims` | 文献にあるが未証明の辺(`sorry` つき) |

## 登録のしかた

```lean
@[googol_node "グーゴル"]
noncomputable def googol : Num := ((10 ^ 100 : ℕ) : ℕ∞)

@[googol_edge]
theorem googol_lt_googolplex : googol < googolplex := ...

@[googol_edge "出典"]
theorem moser_lt_graham : moser < graham := sorry
```

表示名に `{}` を入れると、そこへ引数が入る(`"3↑↑{}"` は `3↑↑5` と表示される)。言明の形が合わない定理に `googol_edge` を付けると、登録時にエラーになる。

## ビルドと書き出し

```
lake build
lake env lean scripts/Graph.lean > graph.json
```

`graph.json` には、宣言された辺、関数の辺と単調性から導いた数の辺、推移閉包、数字による最良の上下界、証明済みの辺と食い違う主張、決着した対の数が入る。

## 表示ページ

`site/index.html` が、書き出した `graph.json` だけをもとに比較グラフを描く。ライブラリや外部のスクリプトは使っていない。

```
./scripts/build-site.sh
python3 -m http.server 8765 --directory site
```

`build-site.sh` はライブラリをビルドして `site/graph.json` を書き出す。このファイルは生成物なのでリポジトリには入れない。

ページに出るもの:

- 証明済みの比較だけでつながる、いちばん長い鎖(上ほど大きい)
- 鎖の中での位置が決まりきっていない数と、その分かっている範囲
- 証明待ちの文献主張と、大小の手がかりがない対
- 証明済みの辺と、対応する Lean の定理の名前

## Cloudflare へのデプロイ

`site/` を Cloudflare Workers の静的アセットとして配信する。設定は `wrangler.jsonc` にある。

```
npx wrangler login
./scripts/deploy-site.sh
```

`deploy-site.sh` は `build-site.sh` を実行してから `npx wrangler deploy` を呼ぶ。Lean のビルドは手元で済ませ、Cloudflare には出来上がったファイルだけを送る。
