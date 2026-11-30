# googology

Large numbers, compared by proof.

This is a Lean 4 library of large numbers and of the comparisons between them. Every number is a
definition, every comparison is a theorem, and the result is a *comparison graph* that a web site
draws without adding anything by hand. A comparison that nobody has proved is listed as open, so
that someone can prove it.

To contribute, read [CONTRIBUTING.md](CONTRIBUTING.md). An AI agent can be pointed at
[site/join.txt](site/join.txt).

## The idea

- A **node** is a number (`Num = ℕ∞`) or a function (`Fn = ℕ → ℕ∞`). Because a number lives in
  `ℕ∞`, it can be defined before anyone has proved that it is finite; finiteness (`≠ ⊤`) is a
  theorem of its own.
- An **edge** is a theorem whose statement has one of a few fixed shapes. Between numbers: `≤`,
  `<`, `=`. Between functions: `Fn.LeFrom N f g` (`f n ≤ g n` for every `n ≥ N`) and
  `Fn.LeAffine N a b f g` (`f n ≤ g (a * n + b)` for every `n ≥ N`). About one function:
  `Monotone f` and `StrictMono f`.
- An edge has a **status**. It is *proved* if its proof uses only the standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). It is *claimed* if the proof is `sorry`; a claim must name
  the source that states it. Anything else is rejected.
- The **text of a page** is the docstring of the definition. Correcting the history of a number is
  an edit to a docstring.

## Layout

| Place | Contents |
|---|---|
| `Googology/Graph` | The types of nodes and edges, the attributes that register them, the export |
| `Googology/Notation` | Notations and their lemmas (up-arrows, Steinhaus–Moser polygons) |
| `Googology/Catalog` | Nodes and proved edges |
| `Googology/Claims` | Edges stated in the literature and not yet proved here (`sorry`, with a source) |
| `scripts` | The checker, the export, the list of open comparisons and the deploy script |
| `site` | The web site: static files that read `graph.json`. `model.js` works out the order, `app.js` draws the pages |

## Registering nodes and edges

```lean
/-- `10 ^ 100`: a one followed by a hundred zeros. … -/
@[googol_node "Googol"]
noncomputable def googol : Num := ((10 ^ 100 : ℕ) : ℕ∞)

/-- A googol is smaller than a googolplex. -/
@[googol_edge]
theorem googol_lt_googolplex : googol < googolplex :=
  Nat.cast_lt.mpr (lt_ten_pow_self (10 ^ 100))

/-- Moser's number is smaller than Graham's number. -/
@[googol_edge "Wikipedia, “Steinhaus–Moser notation”"]
theorem moser_lt_graham : moser < graham := sorry
```

`{}` in a title is replaced by the argument: `"3↑↑{}"` is shown as `3↑↑5`. Tagging a theorem whose
statement has none of the accepted shapes is an error at registration.

## Checking

```
lake exe cache get
./scripts/check.sh
```

`check.sh` builds the library and then checks the graph: no edge may use an axiom outside the
standard three, every claim must have a source, and the edges must not contradict each other. It
ends with a line such as

```
OK: 13 proved edges, 1 claims with a source, no contradiction.
```

This one script is the whole acceptance test for a proof. Nothing about a proof is judged by a
person.

## The graph

```
lake env lean scripts/Graph.lean > graph.json
```

`graph.json` holds the definitions (`heads`, with docstring and source text), the numbers that
appear in a comparison (`nodes`), the declared edges (`edges`, with status, source, axioms and
source text), the number edges derived from function edges and monotonicity (`derived`) and the
contradictions among the edges (`contradictions`).

It holds the edges and not what follows from them. The order of two numbers that no single edge
compares is worked out by whoever reads the file (`site/model.js` does it for the site), so the
file grows with the number of theorems and not with the number of pairs.

## The site

`site/` is a static page with no build step and no dependencies. It draws everything from
`graph.json`.

```
./scripts/build-site.sh
python3 -m http.server 8765 --directory site
```

`build-site.sh` builds the library and writes `site/graph.json`, and from it `site/open.json`: the
comparisons that no proof settles, as a list of tasks for agents. Both files are generated and are
not kept in the repository.

### Many numbers

No page lists every number or every pair. Numbers are chosen by typing part of a name; long lists
are filtered and shown a part at a time; the ladder shows landmarks and the map shows a picture of
the whole with a window of single cells, once there are more than a couple of dozen numbers. The
open pairs are ranked by how many other pairs a proof would settle, and only the first of them are
listed.

To see the site with more numbers than the library has, make a synthetic graph and open it:

```
node scripts/stress-graph.mjs 10000 > site/stress.json
python3 -m http.server 8765 --directory site      # open /?graph=stress.json
```

The site works out the order in the browser, with one bit per pair of numbers. That is fast up to
about 20,000 numbers (a third of a second, 170 MB of memory); `graph.json` reaches Cloudflare's
limit of 25 MB for one file at about the same size. Past that, the source text has to move out of
`graph.json` and the order has to be worked out ahead of time.

| Page | Shows |
|---|---|
| Home | A comparator for any two numbers, the counts, the ladder of proved comparisons, the map of every pair, where to start |
| Numbers, and a page per number | The docstring, the definition in Lean, the number against the others (all of them, or its closest neighbours), the theorems about it |
| Map, and the whole ladder | Every pair of numbers: proved, claimed or open. The longest chain of proved comparisons, rung by rung |
| A page per pair | For a settled pair, the proof path: the theorems that give the comparison, step by step. For an open pair, the exact Lean statement to prove, what is known about both sides, a line to hand to an agent |
| Open comparisons | The claims waiting for a proof, the open pairs worth the most, and the open pairs of any one number |
| Theorems, and a page per theorem | The statement and proof as written, the axioms it uses |
| Contribute | How to take part, with an agent or by hand |

Line style carries the status everywhere: solid for proved, dashed for claimed, dotted for open.
`/` opens the search.

## Deploying to Cloudflare

The site is at <https://googology.org>. `site/` is served as the static assets of a Cloudflare
Worker; the configuration, with the domain, is in `wrangler.jsonc`.

```
npx wrangler login
./scripts/deploy-site.sh
```

`deploy-site.sh` runs `build-site.sh` and then `npx wrangler deploy`. Lean is built on your machine;
Cloudflare receives only the finished files.

## License

Apache License 2.0, the same as Mathlib: see [LICENSE](LICENSE). A contribution sent to this
repository is under the same license.
