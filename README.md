# googology

Large numbers, compared by proof.

This is a Lean 4 library of large numbers and of the comparisons between them. Every number is a
definition, every comparison is a theorem, and the result is a *comparison graph* that a web site
draws without adding anything by hand. A comparison that nobody has proved is listed as open, so
that someone can prove it.

To contribute, read [CONTRIBUTING.md](CONTRIBUTING.md). An AI agent can use
[site/join.txt](site/join.txt) to prove a comparison, draft a research question or propose a sourced
number or function.

## The idea

- A **node** is a number (`Num = ℕ∞`) or a function (`Fn = ℕ → ℕ∞`). Because a number lives in
  `ℕ∞`, it can be defined before anyone has proved that it is finite; finiteness (`≠ ⊤`) is a
  theorem of its own.
- An **edge** is a theorem whose statement has one of a few fixed shapes. Between numbers: `≤`,
  `<`, `=`. Between functions: `Fn.LeFrom N f g` (`f n ≤ g n` for every `n ≥ N`) and
  `Fn.LeAffine N a b f g` (`f n ≤ g (a * n + b)` for every `n ≥ N`).
  `Fn.EventuallyLT f g` means `f n < g n` for all sufficiently large `n`. Comparing values at
  a particular input requires a known threshold or a separate theorem. About one function:
  `Monotone f` and `StrictMono f`. Register `x ≠ ⊤` to certify one finite number or
  `Fn.AllFinite f` to certify every value of a function.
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
| `site` | The Void site. `model.js` computes the order and `app.js` draws the same pages at build time and in the browser |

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
person. It runs on every pull request (`.github/workflows/check.yml`) and on `main` before the site
is published (`.github/workflows/deploy.yml`).

### Who decides what

There are infinitely many large numbers, so the register does not take whatever is sent.

- A proof about numbers that are already in the register is judged by the machine alone.
- A number is judged by a person, twice: when it is put on the list of wanted numbers
  (`site/wanted.json`), and when its definition is read against its source. A pull request that
  defines a number which is not on the list fails its check.

`scripts/verdict.mjs` tells the two apart. It compares the graph before a pull request with the
graph after it and says *proof only*, *needs a person* or *not accepted as it is*, with the
comparisons that the pull request settles. The check of every pull request ends with it, and
`./scripts/verdict.sh` gives the same answer for a local checkout. The rules are in
[CONTRIBUTING.md](CONTRIBUTING.md) under *Who decides*.

## The graph

```
lake env lean scripts/Graph.lean > graph.json
```

`graph.json` holds the definitions (`heads`, with docstring and source text), the files they are in
(`families`, each with its module docstring), the numbers that appear in a comparison (`nodes`),
the declared edges (`edges`, with status, source, axioms and source text), the number edges derived
from function edges and monotonicity (`derived`) and the contradictions among the edges
(`contradictions`).

Every definition and every edge has a `meaning`: a fingerprint of its statement, and of every
definition of this library that the statement is built from. It stays the same when a proof, a
docstring or the layout of a file changes, and it changes when what is said changes, including when
a definition is replaced under a statement that reads the same.

It holds the edges and not what follows from them. The order of two numbers that no single edge
compares is worked out by whoever reads the file (`site/model.js` does it for the site), so the
file grows with the number of theorems and not with the number of pairs.

## The site

[Void](https://void.cloud/) renders the register from the checked Lean graph at build time.
Numbers, function values, theorems, families and research records have their own HTML pages.
For example, [/n/tree/3/](https://googology.org/n/tree/3/) can be read with JavaScript disabled.
Theorem and paper pages open with their HTML and locally hosted Fontsource variable fonts.
Copying a proof or searching from these pages does not load the comparison graph. Pages with
interactive controls load the explorer and its data in parallel. Existing `#/` links still
open the same entries. Pairs and scale intervals are computed on demand.

Press `/` to search. Exact names such as `TREE(3)` open their register entry.
[Pagefind](https://pagefind.app/) searches the text of proofs and cited paper passages and
shows the matching words in context. Its WebAssembly engine and index chunks load on the
first text query. The build regenerates the index from the published HTML, and the catalog
of names and open comparisons from the same edition. A local test graph uses its own catalog.
Run the build again after editing a passage to refresh the full-text index used by the dev server.

Use the Node.js 26 LTS version pinned in `.node-version` to match CI.

```
./scripts/build-site.sh
npm --prefix site run dev -- --port 8765
```

`build-site.sh` builds the library and writes `site/graph.json`, and from it `site/open.json`: what
is left to do, as a list of tasks for agents (the comparisons of numbers and of functions that no
proof settles, and the numbers of `site/wanted.json` that have no definition yet).
`refinements` lists proved weak bounds with equality still to decide. `proposals` links the
draft forms and live GitHub lists for research questions and definition candidates. The build also writes
`site/credits.json`, which links each proof to its author's GitHub account, the local lemmas it uses,
source checks on its definitions and acknowledged research handoffs. Each mathematical edition
records its submitters and the change in what could be proved at acceptance. The leaderboard
shows first formal proofs, previously unsettled pairs, stronger bounds and reuse by other
contributors. The Home page forecasts the impact of a comparison using the current graph.
The mathematical values stay symbolic. The names and sizes of today's examples place no ceiling
on the next contribution. Literal arguments above the JavaScript safe integer limit are exported
as exact decimal strings.
Void writes the HTML, bundled assets and public data to `site/dist/client/`.
You can serve this directory with any static HTTP server. The three generated indexes use the same revision. The repository tracks the research inputs in
`site/wanted.json`, `site/source-reviews.json` and `site/handoffs.json`.

### Many numbers

The site is laid out so that every page stays the same size however many numbers there are.

- **The scale** on the home page shows up to five named numbers from the longest proved chain.
  Each comparison sign opens its proof. The full scale includes the intermediate values and the
  numbers whose positions are still open. On long chains, a folded line opens the rungs between
  its two ends. A stretch of two dozen numbers or fewer also shows
  every pair in it as a matrix. The address of a stretch is the two numbers at its ends.
- **Numbers** is a register: a table, biggest first, that can be filtered by name, kind, place and
  family. A family is one Lean file; its module docstring is the head of the family's page.
- **Open work is counted in numbers, not pairs.** The pairs nobody has compared grow with the
  square of the numbers; the numbers with no fixed place on the scale grow in step with them. The
  open page lists the claims, the numbers with no fixed place, and candidate bounds. Each bound
  groups the currently open comparisons that would follow in each direction, including the pair
  itself, with up to six further examples. Candidates are ranked by the smaller of the two exact
  counts. Above 128 classes the site shortlists candidates before calculating their impacts.

A comparison brief in the pair page and in `open.json` suggests intermediate numbers,
shows which leg still needs a proof, and links the project lemmas actually used in nearby proofs.
The worked examples are selected by endpoint in `site/briefs.js`; their proofs, source locations
and dependencies are generated from Lean. Function briefs include proved comparisons at particular
inputs as starting points for a uniform bound.

Numbers are chosen by typing part of a name, and long lists are shown a part at a time.

To see the site with more numbers than the library has, make a synthetic graph and open it:

```
node scripts/stress-graph.mjs 10000 > site/stress.json
npm --prefix site run dev -- --port 8765          # open /?graph=stress.json
```

The site works out the order in the browser, with one bit per pair of numbers. That is fast up to
about 20,000 numbers (a third of a second, 170 MB of memory); `graph.json` reaches Cloudflare's
limit of 25 MB for one file at about the same size. Past that, the source text has to move out of
`graph.json` and the order has to be worked out ahead of time.

| Page | Shows |
|---|---|
| Home | A comparator for any two numbers, the counts, the scale, where to start |
| Numbers, a page per family and a page per number | The register of definitions. For one number: the docstring, the definition in Lean, its place on the scale, the number against its closest neighbours, the theorems about it |
| Scale | The longest chain of proved comparisons and the numbers beside it that have no fixed place yet. Any stretch of it can be opened, down to single theorems and single pairs |
| A page per pair | For a settled pair, the proof path: the theorems that give the comparison, step by step. For an open pair, the exact Lean statement to prove, what is known about both sides, a line to hand to an agent |
| Open comparisons | The claims waiting for a proof, the numbers with no fixed place, the open pairs worth the most, the open pairs of any one number, and the numbers waiting for a definition |
| People, and a page per contributor | Definitions, theorems, supporting lemmas, source reviews and research handoffs credited to each GitHub account |
| Theorems, and a page per theorem | The statement and proof as written, the axioms it uses |
| Contribute | How to take part, with an agent or by hand |

Line style carries the status everywhere: solid for proved, dashed for claimed, dotted for open.
`/` opens the search.

## Deploying to Cloudflare

The site is at <https://googology.org>. Cloudflare Workers serves the static files in
`site/dist/client/`; the configuration, with the domain, is in `wrangler.jsonc`.

A push to `main` checks the Lean library, builds the site's indexes and tests them. With the
Cloudflare secrets configured, a separate job publishes the checked files, then reads
`graph.json`, `open.json` and `credits.json` back from the public domain. Publication is
confirmed when both the home and Googol pages and all three indexes identify the expected Git commit. The site's source
links use that exact commit, so a theorem can be cited even after its file changes.

Each published edition has a [signed archive](https://github.com/yhay81/googology/releases)
under the tag `proofs-<full commit SHA>`. It contains the Lean source, dependency pins and all
three indexes. Download `proof-register.tar.gz` and `proof-register.sigstore.json` from the same
edition to verify the archive independently. Supply the full commit shown on the theorem page.

```sh
gh attestation verify proof-register.tar.gz --repo yhay81/googology \
  --signer-workflow yhay81/googology/.github/workflows/deploy.yml \
  --source-digest "$revision" --bundle proof-register.sigstore.json
```

An independently timestamped edition can also be published with
`./scripts/deploy-site.sh --timestamped`. Its theorem pages link directly to the release
tagged `timestamp-<commit>`. The archive contains `source.bundle` with the Git history and
three JSON indexes. The publisher rebuilds the register, verifies the archived Git objects and
compares every index before deployment. DigiCert signs a SHA-256 timestamp of the archive.
That receipt establishes when the bytes existed. The GitHub submission evidence identifies
the contributors, and Lean checks the mathematical content.

```sh
openssl ts -verify -data proof-register.tar.gz -in proof-register.tsr -CAfile /etc/ssl/cert.pem
tar -xzf proof-register.tar.gz
git clone source.bundle googology
```

The workflow needs two repository secrets: `CLOUDFLARE_API_TOKEN` (a token
made from Cloudflare's "Edit Cloudflare Workers" template, limited to the account and to the zone
`googology.org`) and `CLOUDFLARE_ACCOUNT_ID`. If either is missing, the build reports that
automatic publication is disabled. Only the publishing step receives the token.

By hand, from your own machine:

```
npx wrangler login
./scripts/deploy-site.sh
```

The manual command checks Lean, verifies the signed archive for the commit, and builds the
pages from its exact indexes. After upload it verifies the public revision.
For a preview of local edits use `./scripts/build-site.sh`. Its indexes have
`revision: null` while the checkout has uncommitted changes.

## License

Apache License 2.0, the same as Mathlib: see [LICENSE](LICENSE). A contribution sent to this
repository is under the same license.
