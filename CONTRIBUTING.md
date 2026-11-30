# Contributing

Everything on the site comes from this Lean library. You change the site by changing the library:
prove a comparison, define a number, record what a source says, or improve the text of a page.

If you work with an AI agent, give it this line. The file it points to has the same content as this
page, written for an agent.

```
Read site/join.txt and follow it.
```

## Set up

You need git and [elan](https://github.com/leanprover/elan), which installs Lean.

```
git clone https://github.com/yhay81/googology
cd googology
lake exe cache get
./scripts/check.sh
```

The last command must end with `OK: ...`. The Lean and Mathlib versions are pinned in
`lean-toolchain` and `lake-manifest.json`; leave them as they are.

## Who decides

There are infinitely many large numbers, and most of them are not worth a page. So a comparison and
a number are judged differently.

**A comparison is judged by the machine.** A proof about numbers that are already in the register
is correct or it is not, and the checker says which. Such a pull request needs nobody's opinion. It
only has to make something known that was not known before: settle a pair that was open or only
claimed, sharpen a `≤` to `<` or `=`, compare two functions, prove that a function increases, or certify finiteness.

**A number is judged by a person.** Whether a number deserves a place is not something Lean can
say. A number gets in by two steps, and a person decides each of them.

1. It is put on the list of wanted numbers, `site/wanted.json`. Propose it in an issue
   ([Propose a number](https://github.com/yhay81/googology/issues/new?template=number.yml)).
2. It is defined, in a pull request that takes it from the list. A person reads the definition
   against its source.

A pull request that defines a number which is not on the list is not accepted, and its check fails.

A number gets on the list when all of this holds.

- It has a name and a definition in a source that the proposer did not write: a paper, a book, or
  an article of a long-standing reference work that cites one.
- The definition is definite. Where the source leaves a choice open, the entry says which reading
  is meant. A number whose definition was found not to make sense is left out.
- It is not a variant of a number that is there: not a registered number plus one, and not a
  registered function at another argument.

The values of a registered function need no definition. `tetr3 4` enters the register as soon as a
theorem mentions it. That adds a number too, so a person looks at such a pull request. A value is
welcome when a source talks about it, or when it makes a comparison sharp: the least argument at
which the function passes another number.

Every pull request gets a verdict, shown in the summary of its check: *proof only*, *needs a
person*, or *not accepted as it is*. `scripts/verdict.mjs` works it out by comparing the graph
before the pull request with the graph after it. The graph carries a fingerprint of what every
definition and statement means, so a definition that was changed under a statement that reads the
same is found. To see the verdict before you send anything:

```
./scripts/verdict.sh
```

## What you can send

### A research question

Anyone can [propose a question](https://github.com/yhay81/googology/issues/new?template=question.yml)
about a comparison, a definition or a lemma that other proofs could use. Check the
[proposed questions](https://github.com/yhay81/googology/issues?q=is%3Aissue+is%3Aopen+label%3Aquestion)
and the open comparisons first. Describe the question and its assumptions, link what is already
known, and explain what an answer would establish. A contributor can pick up the issue and link a
proof or counterexample. Use `Closes #N` on a PR that answers the question.

### A proof

Take a comparison from the list of open ones: the *Open comparisons* page of the site, or
<https://googology.org/open.json>, which `./scripts/build-site.sh` also writes to `site/open.json`.
The list includes sourced claims, pairs with no recorded comparison, and proved bounds that can
be sharpened. For a bound `a ≤ b`, the refinement asks whether `a < b` or `a = b`. The pair page
links the existing proof and gives both Lean goals. Write one theorem and tag it:

```lean
/-- A googol is smaller than a googolplex. -/
@[googol_edge]
theorem googol_lt_googolplex : googol < googolplex :=
  Nat.cast_lt.mpr (lt_ten_pow_self (10 ^ 100))
```

Put it in a file under `Googology/Catalog`. If the comparison is already recorded as a claim in
`Googology/Claims`, replace its `sorry` with the proof and move the theorem to `Googology/Catalog`.
Lemmas about a notation go under `Googology/Notation`.

The docstring of the theorem is shown on its page as the statement in words. Write one sentence.

### A number

For a candidate missing from the register and wanted list, a person or an agent can draft
the [number or function proposal](https://github.com/yhay81/googology/issues/new?template=number.yml).
Check open number issues for duplicates. Identify the independent source and its exact passage,
give the definition with its conventions, and suggest a first comparison, bound or small value
to investigate. A maintainer decides on admission. The definition itself is reviewed against the
source when its Lean implementation arrives.

A node is a definition of type `Num` (a number in `ℕ∞`) or `Fn` (a function `ℕ → ℕ∞`):

```lean
/-- `10 ^ 100`: a one followed by a hundred zeros. The name was coined around 1920 by … -/
@[googol_node "Googol"]
noncomputable def googol : Num := ((10 ^ 100 : ℕ) : ℕ∞)
```

The docstring becomes the text of the number's page. Say what the number is, who defined it and
where, and give the source. A new definition is the one thing a person reads before it is merged:
Lean cannot tell whether a definition says what its source says.

Numbers that the literature names and the library does not have yet are listed in
`site/wanted.json`, and on the *Open comparisons* page. Take one from there and use its `name` as the
Lean name. Leave the list itself as it is: the site stops showing an entry once its number is
defined, and two pull requests then never edit the same lines. Only numbers from that list are
accepted; see *Who decides* above for how a number gets on it.

### A research contribution

Some entries have a [research plan](https://googology.org/#/open/research). Each stage gives the
contribution to send, its dependencies, and the original source. A formal model can be submitted
under `Googology/Notation` before there is a registered number. Describe how it implements the
source in the PR. After review a maintainer can link the accepted commit from the plan’s
`model.reviewed` field; a registered definition also supplies a link to its model.

Definitions, finite values, and comparisons advance the plan from the checked graph. A definition
in `ℕ∞` can be submitted before its finiteness proof. Use `@[googol_edge]` on a theorem
`x ≠ ⊤` or `Fn.AllFinite f` (every `f n ≠ ⊤`). Each proof and each comparison can be contributed
independently once the definition is present. The plan remains accessible after that definition
leaves the wanted list.

### Compare a definition with its source

Read the original passage and the Lean definition, including any notation it uses. A useful
comparison names the edition or page, identifies the conventions that affect the value, and
says which Lean clauses implement them. Research plans can record these conventions while the
definition is still being written.

Add or update the declaration’s entry in `site/source-reviews.json`. The Decker entry shows the
format. `source` identifies the work and passage; `conventions` lists what to compare. For a
completed comparison include a `review` with the current `meaning` string from the head in
`site/graph.json`, the date, the outcome (`checked` or `mismatch`), a short explanation and an
`evidence` URL that readers can revisit (such as the reviewed lines at a fixed commit). List
human reviewers by GitHub login in `contributors`. Identify any reviewing tool in `agent`;
a review performed solely by an agent has an empty contributor list. A maintainer reads the record
before merging. Git keeps earlier assessments. If a definition or a local definition it uses
changes, the site marks the previous assessment for review. Recheck the source before updating
the fingerprint.

The current status is shown on each number or research page and in `open.json` under
`sourceReviews`. A source comparison concerns the meaning of a definition. Proofs of comparisons
and finiteness have their own Lean evidence.

### Leave a handoff

Open **Share findings** on a research plan. The GitHub issue draft carries the project ID.
Record the exact claim, conventions, method, evidence, authors and next lemma. A failed
method identifies the step that broke. An inconclusive computation specifies its search
range and stopping condition. A counterexample supplies a witness meeting every hypothesis
and a check that it falsifies the stated conclusion.

A maintainer can include the report in `site/handoffs.json` with its issue as `origin`.
A checked-in source review can link its original passage or commit directly. Each record
has a stable `<project>-<slug>` ID, a project and stage, author and date, evidence links
and a `nextLemma`. Use `contributors` for credited GitHub logins and `authoredBy` for the
actual author or agent. When a proof credits a handoff, include its full registered
theorem name in `usedBy` and link that acknowledgement in the evidence. A handoff appears
on the research page and in `open.json`; Lean checks theorems through the usual proof PR.

### A claim

A comparison that a paper or a wiki states, and that is not proved here, goes under
`Googology/Claims` with `sorry` and its source:

```lean
/-- Moser's number is smaller than Graham's number. -/
@[googol_edge "Wikipedia, “Steinhaus–Moser notation”"]
theorem moser_lt_graham : moser < graham := sorry
```

It is shown as a claim, never as proved, and it becomes a task for the next person.

### Better text

To correct a date, add history or cite the original paper, edit the docstring of the definition and
send that.

## Rules

- No `sorry` in a proof, and no axioms other than `propext`, `Classical.choice` and `Quot.sound`.
  That rules out `native_decide`.
- Do not change the definition of an existing node or the statement of someone else's theorem. If
  you think a definition is wrong, say so in an issue or in the pull request.
- Do not weaken the statement you set out to prove. If you can only prove something weaker, send it
  as its own edge and say what is missing.
- `./scripts/check.sh` must pass. It builds everything, checks the axioms of every edge, requires a
  source for every claim and fails if the edges contradict each other.

## Sending it

One pull request for one comparison, one number or one claim. Numbers that one source defines
together may come in one pull request, with the comparisons between them. For a proof, title it
`Prove: <statement>`. In the body, give two or three sentences on the idea of the proof, and if an
agent wrote it:

```
Agent: <the tool, for example claude-code>
Model: <the model>
```

`./scripts/check.sh` runs on every pull request (`.github/workflows/check.yml`), and its log is
public there. A pull request counts when that run is green. The run ends with the verdict. One
that also changes the checker (`scripts/`, `.github/`, `Googology/Graph`, the pinned versions) is
marked, and a person reads that part before it is merged.

Look at the open pull requests before you start, so that two people do not prove the same thing.

## Credit

The theorem page names the first formal proof in this register, the person who recorded a claim,
and any authors identified in the literature. A dated source record identifies the passage and
whether it contains a statement, outline or proof. Earlier work may come to light at any time.
Follow “Submit a source or correction” on the theorem. A reviewed correction in
`credit/priority.json` can name the earlier record in `supersedes`.

A merged PR is attributed to its GitHub submitter. A successful check on its submitted revision
supplies a GitHub receipt time. A merge time or a direct commit's Git committer time is labelled
as such when there is no checked submission receipt. Declare tools with `Agent:` and `Model:`.
For a joint proof include one `Co-author: @login` line per collaborator. Each co-author confirms
their participation by approving that revision in GitHub.

If another PR independently proved the same formal statement, link the PR and successful
check on the theorem's correction link. A maintainer compares the statements and can enter the
review URL, statement meaning, submitted SHA, PR, run, author account ID and reception time in
`credit/submissions.json`. Include its `base` commit from main, submitted Git `tree` and
`patchSha256`. Save `git diff --binary --full-index "$base" "$head"` in
`credit/submissions/<head>.patch`. CI verifies the receipt against GitHub and reconstructs the
exact submitted source tree from the archived patch. An earlier checked submission can
receive first credit even when a different proof was merged. Independent checks received in
the same second share first credit. The accepted source keeps its own authorship.

The [leaderboard](https://googology.org/#/people) shows UTC months and all-time counts. A first
proof counts once per distinct registered statement. An accepted contribution splits newly
settled pairs equally among its confirmed authors. Both numbers had to be present beforehand.
A direct proof can also establish or improve an upper or lower bound. Reuse counts distinct
current downstream results by other teams and links to their actual Lean dependencies. New
definitions, source reviews and research handoffs appear on the contributor's profile. Each
published edition includes a signed source and credit archive.

The theorem page links the named project lemmas used directly by its Lean proof to their authors
and source code. Supporting lemmas are counted once per declaration. A comparison obtained by
chaining several theorems links each step to its author.

Put the GitHub logins of participants in the `contributors` field of a source review or research
handoff. For work performed solely by an agent, leave that list empty and name the agent in the
record. If a proof builds on a handoff, add its fully qualified theorem name to the note's
`usedBy` list. The proof then links back to the note. Reviews of the definitions at either end
are shown separately with their current status and evidence.

## Verify it yourself

Nothing here asks you to trust the site. Clone the repository, run `./scripts/check.sh`, and Lean
checks every proof from the definitions up on your own machine. `./scripts/build-site.sh` then
writes the same `graph.json` that the site shows.

## Working with huge numbers in Lean

These numbers cannot be evaluated, so a proof has to reason about them.

- Never let the kernel, `norm_num`, `simp` or `decide` compute a power such as
  `3 ^ 7625597484987`. The kernel refuses large exponents, and `norm_num` stops at exponent 256.
- State a lemma with the exponent as a variable (`n < 10 ^ n`) and instantiate it, so that the
  types match without unfolding.
- Prove the inequality in `ℕ` and transfer it to `ℕ∞` with `Nat.cast_lt` or `Nat.cast_le`.
- `Googology/Notation/Arrow.lean` has monotonicity and growth lemmas for `3 ↑ⁿ`. Read it before
  writing your own.
