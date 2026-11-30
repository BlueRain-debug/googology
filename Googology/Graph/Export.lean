import Googology.Graph.Attr
import Std.Data.HashMap

/-!
# Exporting the graph

Collects the registered nodes and edges, derives number edges from function edges and monotonicity,
and writes everything as JSON.

An edge has one of three states. It is `proved` if its proof uses only the standard axioms,
`claimed` if it depends on `sorryAx`, and `nonstandard` if it uses any other axiom. Only `proved`
edges count as proved.

The export holds the edges, not their consequences. What follows from the edges by transitivity is
quadratic in the number of nodes, so it is left to the reader of the file: the web site computes it
in the browser. The one consequence checked here is that the edges do not contradict each other,
and that takes time linear in the size of the graph.
-/

open Lean Meta

namespace Googology.Graph

/-- An order edge for cycle checking, strict or weak. Function endpoints compare at the same n. -/
structure NumEdge where
  lhs : Nat
  rhs : Nat
  strict : Bool
  proved : Bool
  deriving Inhabited

/-- The strongly connected components of a graph. `succ[i]` lists the nodes that the edges from `i`
lead to. The result gives every node the number of its component. -/
def components (succ : Array (Array Nat)) : Array Nat := Id.run do
  let n := succ.size
  -- The nodes in the order in which a depth-first search leaves them.
  let mut seen := Array.replicate n false
  let mut order : Array Nat := #[]
  for root in [0:n] do
    if !seen[root]! then
      seen := seen.set! root true
      let mut stack : Array (Nat × Nat) := #[(root, 0)]
      while !stack.isEmpty do
        let (v, k) := stack.back!
        let out := succ[v]!
        if k < out.size then
          stack := stack.set! (stack.size - 1) (v, k + 1)
          let w := out[k]!
          if !seen[w]! then
            seen := seen.set! w true
            stack := stack.push (w, 0)
        else
          stack := stack.pop
          order := order.push v
  -- The same graph with every edge turned round.
  let mut pred : Array (Array Nat) := Array.replicate n #[]
  for v in [0:n] do
    for w in succ[v]! do
      pred := pred.modify w (·.push v)
  -- `n` marks a node that has no component yet.
  let mut comp := Array.replicate n n
  let mut next := 0
  for idx in [0:n] do
    let root := order[n - 1 - idx]!
    if comp[root]! == n then
      comp := comp.set! root next
      let mut stack : Array Nat := #[root]
      while !stack.isEmpty do
        let v := stack.back!
        stack := stack.pop
        for w in pred[v]! do
          if comp[w]! == n then
            comp := comp.set! w next
            stack := stack.push w
      next := next + 1
  return comp

/-- The endpoints of the strict edges that lie on a cycle, one for each component that has one.
Such a cycle says that a number is smaller than itself. -/
def strictCycles (n : Nat) (es : Array NumEdge) : Array Nat := Id.run do
  let mut succ : Array (Array Nat) := Array.replicate n #[]
  for e in es do
    succ := succ.modify e.lhs (·.push e.rhs)
  let comp := components succ
  let mut bad : Array Nat := #[]
  let mut found : Std.HashSet Nat := {}
  for e in es do
    if e.strict && comp[e.lhs]! == comp[e.rhs]! && !found.contains comp[e.lhs]! then
      found := found.insert comp[e.lhs]!
      bad := bad.push e.lhs
  return bad

/-- The table of endpoints, numbered as they are added. -/
structure Table where
  nodes : Array Endpoint := #[]
  index : Std.HashMap String Nat := {}
  /-- The values of each function that are in the table: the argument and the number of the node. -/
  values : Std.HashMap Name (Array (Nat × Nat)) := {}

def Table.add (t : Table) (e : Endpoint) : Table × Nat :=
  match t.index[e.id]? with
  | some i => (t, i)
  | none =>
    let i := t.nodes.size
    let values := match e.head, e.natArg with
      | some h, some k => t.values.insert h ((t.values.getD h #[]).push (k, i))
      | _, _ => t.values
    ({ nodes := t.nodes.push e, index := t.index.insert e.id i, values }, i)

def Table.valuesOf (t : Table) (head : Option Name) : Array (Nat × Nat) :=
  match head with
  | some h => t.values.getD h #[]
  | none => #[]

def applied (f : Endpoint) (k : Nat) : Endpoint :=
  { id := s!"{f.id} {k}", kind := "num", head := f.head, natArg := some k, args := #[toString k] }

/-- Builds a title. The arguments replace `{}` in the title if it has one; otherwise they follow in
parentheses. For a function without arguments, `{}` becomes `n`. -/
def fillTitle (t : String) (args : Array String) : String :=
  let joined := ", ".intercalate args.toList
  if (t.splitOn "{}").length > 1 then t.replace "{}" (if args.isEmpty then "n" else joined)
  else if args.isEmpty then t
  else s!"{t}({joined})"

def Endpoint.title (titles : Std.HashMap Name String) (e : Endpoint) : String :=
  match e.lit, e.head with
  | some k, _ => toString k
  | none, some h => fillTitle (titles.getD h h.toString) e.args
  | none, none => e.id

/-- Keep small JSON integers compatible with earlier clients and preserve every digit
of larger literal parameters when read by JavaScript. Named numbers stay symbolic. -/
def exactNatJson (n : Nat) : Json :=
  if n ≤ 9007199254740991 then Lean.toJson n else Json.str (toString n)

def Endpoint.toJson (titles : Std.HashMap Name String) (e : Endpoint) : Json :=
  Json.mkObj [
    ("id", e.id), ("kind", e.kind), ("title", e.title titles),
    ("head", match e.head with | some h => Lean.toJson h | none => Json.null),
    ("natArg", match e.natArg with | some k => exactNatJson k | none => Json.null),
    ("lit", match e.lit with | some k => exactNatJson k | none => Json.null)]

def statusStr (proved : Bool) : String := if proved then "proved" else "claimed"

/-- The axioms a proof may use. -/
def standardAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- The state of an edge, from the axioms its proof uses. -/
def edgeStatus (axioms : Array Name) : String :=
  if axioms.any (fun a => a != ``sorryAx && !standardAxioms.contains a) then "nonstandard"
  else if axioms.contains ``sorryAx then "claimed"
  else "proved"

/-- The lines of the source files read so far. -/
abbrev Sources := Std.HashMap String (Array String)

/-- The docstring of a declaration, the file and lines where it is written, and its source text.
Each file is read once. -/
def declInfo (decl : Name) : StateT Sources CoreM (List (String × Json)) := do
  let env ← getEnv
  let doc ← findDocString? env decl
  let docJson : Json := match doc with
    | some d => Json.str d
    | none => Json.null
  let some mod := env.getModuleFor? decl | return [("doc", docJson)]
  let file := mod.toString.replace "." "/" ++ ".lean"
  let some ranges ← findDeclarationRanges? decl
    | return [("doc", docJson), ("module", toJson mod), ("file", file)]
  let first := ranges.range.pos.line
  let last := ranges.range.endPos.line
  let lines ← match (← get)[file]? with
    | some ls => pure ls
    | none =>
      let text ← match ← (IO.FS.readFile file).toBaseIO with
        | .ok t => pure t
        | .error _ => pure ""
      let ls := (text.splitOn "\n").toArray
      modify (·.insert file ls)
      pure ls
  let code := "\n".intercalate (lines.extract (first - 1) last).toList
  return [("doc", docJson), ("module", toJson mod), ("file", file), ("line", first),
    ("endLine", last), ("code", code)]

/-- Whether a constant belongs to this library and not to Lean or Mathlib. -/
def isOurs (env : Environment) (c : Name) : Bool :=
  match env.getModuleFor? c with
  | some mod => mod.getRoot == `Googology
  | none => true

/-- What one declaration says by itself: a hash of its type, and of its value unless it is a
theorem, with the declarations of this library that it mentions. -/
structure Said where
  hash : UInt64
  mentions : Array Name
  deriving Inhabited

def saidBy (env : Environment) (c : Name) : Said :=
  match env.find? c with
  | none => { hash := hash c.toString, mentions := #[] }
  | some info =>
    let (exprs, more) : Array Expr × List Name := match info with
      | .thmInfo v => (#[v.type], [])
      | .defnInfo v => (#[v.type, v.value], [])
      | .opaqueInfo v => (#[v.type, v.value], [])
      | .inductInfo v => (#[v.type], v.ctors)
      | other => (#[other.type], [])
    let h := exprs.foldl (fun h e => mixHash h (hash (toString e))) (hash c.toString)
    let used : NameSet := exprs.foldl (fun s e => e.getUsedConstants.foldl (·.insert ·) s) {}
    let used := more.foldl (·.insert ·) used
    { hash := h, mentions := used.toArray.filter fun d => d != c && isOurs env d }

/-- A fingerprint of what a declaration means: it changes when the statement of a theorem changes,
when a definition changes, and when anything in this library that they are built from changes. It
does not change when a proof, a docstring or the layout of a file changes.

The statement of a theorem can stay the same letter for letter while a definition under it is
replaced. Comparing the fingerprints of two versions of the library finds that. It is a 64-bit
hash, which is enough to find a change and is not a cryptographic proof that there is none. -/
def meaningOf (env : Environment) (c : Name) : StateM (Std.HashMap Name Said) String := do
  let mut seen : NameSet := NameSet.empty.insert c
  let mut todo : Array Name := #[c]
  let mut parts : Array (String × UInt64) := #[]
  while !todo.isEmpty do
    let d := todo.back!
    todo := todo.pop
    let said ← match (← get)[d]? with
      | some s => pure s
      | none =>
        let s := saidBy env d
        modify (·.insert d s)
        pure s
    parts := parts.push (d.toString, said.hash)
    for x in said.mentions do
      unless seen.contains x do
        seen := seen.insert x
        todo := todo.push x
  let sorted := parts.qsort fun a b => a.1 < b.1
  return toString (sorted.foldl (fun h p => mixHash h p.2) 7)

/-- Named theorems of this library that actually occur in a proof term. Synthetic
compiler declarations and theorems of dependencies do not make useful reading suggestions. -/
def proofLemmas (env : Environment) (decl : Name) : Array Name := Id.run do
  let some (.thmInfo thm) := env.find? decl | return #[]
  let names := thm.value.getUsedConstants.filter fun c =>
    !c.isInternal && isOurs env c && (env.find? c).any fun info => info matches .thmInfo _
  return names.qsort (fun a b => Name.quickCmp a b == .lt)

/-- The nearest registered theorems in the proof term, including uses inside local helpers. -/
private def registeredProofUses (env : Environment) (registered : NameSet) (decl : Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut found : NameSet := {}
  let mut todo := #[decl]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if c != decl && registered.contains c then
      found := found.insert c
    else if let some info := env.find? c then
      if let some value := info.value? (allowOpaque := true) then
        for d in value.getUsedConstants do
          if Googology.Graph.isOurs env d then todo := todo.push d
  return found.toArray.qsort (fun a b => Name.quickCmp a b == .lt)

/-- The graph, and what the checker needs to know about it. -/
structure Built where
  json : Json
  /-- For each declared edge: its state, and the axioms outside the standard ones. -/
  states : Array (EdgeDecl × String × Array Name)
  /-- The numbers that the edges make smaller than themselves. -/
  contradictions : Array String

/-- Collects the graph. -/
def build : CoreM Built := do
  let env ← getEnv
  let nodeDecls := (nodeExt.getState env).decls
  let edgeDecls := edgeExt.getState env
  let registered := edgeDecls.foldl (fun (s : NameSet) e => s.insert e.decl) {}
  let titles : Std.HashMap Name String :=
    nodeDecls.foldl (fun m d => m.insert d.decl d.title) {}
  let mut sources : Sources := {}
  let mut said : Std.HashMap Name Said := {}
  -- The declared edges and their states.
  let mut table : Table := {}
  let mut declared : Array Json := #[]
  let mut states : Array (EdgeDecl × String × Array Name) := #[]
  let mut cycleEdges : Array NumEdge := #[]
  let mut fnEdges : Array (EdgeDecl × Bool) := #[]
  let mut lemmaNames : NameSet := {}
  for e in edgeDecls do
    let axioms ← collectAxioms e.decl
    let status := edgeStatus axioms
    let proved := status == "proved"
    states := states.push (e, status, axioms.filter fun a => !standardAxioms.contains a)
    let (info, sources') ← (declInfo e.decl).run sources
    sources := sources'
    let (meaning, said') := (meaningOf env e.decl).run said
    said := said'
    let lemmas := if proved then proofLemmas env e.decl else #[]
    lemmaNames := lemmas.foldl (·.insert ·) lemmaNames
    declared := declared.push <| Json.mkObj <| [
      ("lemmas", toJson lemmas),
      ("uses", toJson (if proved then registeredProofUses env registered e.decl else #[])),
      ("decl", toJson e.decl), ("rel", e.rel), ("params", Json.arr (e.params.map exactNatJson)),
      ("lhs", e.lhs.id), ("rhs", e.rhs.id), ("status", status), ("meaning", meaning),
      ("source", match e.source with | some s => Json.str s | none => Json.null),
      ("axioms", toJson axioms)] ++ info
    let (t₁, i) := table.add e.lhs
    let (t₂, j) := t₁.add e.rhs
    table := t₂
    if e.rel == "le" then
      cycleEdges := cycleEdges.push { lhs := i, rhs := j, strict := false, proved }
    else if e.rel == "lt" then
      cycleEdges := cycleEdges.push { lhs := i, rhs := j, strict := true, proved }
    else if e.rel == "eq" then
      cycleEdges := cycleEdges.push { lhs := i, rhs := j, strict := false, proved }
      cycleEdges := cycleEdges.push { lhs := j, rhs := i, strict := false, proved }
    else if e.rel != "finite" then
      fnEdges := fnEdges.push (e, proved)
      -- Beyond the maximum of their thresholds, same-input comparisons hold simultaneously.
      -- A shifted affine comparison can form a cycle without comparing f(n) with itself.
      if e.rel == "eventuallyLt" || e.rel == "leFrom" ||
          (e.rel == "leAffine" && e.params[1]? == some 1 && e.params[2]? == some 0) then
        cycleEdges := cycleEdges.push { lhs := i, rhs := j, strict := e.rel == "eventuallyLt", proved }
  -- Number edges from function edges, applied only at declared endpoints and not chained.
  let declaredValues := table
  let mut derived : Array Json := #[]
  for (e, proved) in fnEdges do
    if e.rel != "leFrom" && e.rel != "leAffine" then continue
    let N := e.params[0]!
    let (a, b) := if e.rel == "leAffine" then (e.params[1]!, e.params[2]!) else (1, 0)
    let mut ks : Array Nat := #[]
    for (k, _) in declaredValues.valuesOf e.lhs.head do
      if N ≤ k && !ks.contains k then ks := ks.push k
    for (k, _) in declaredValues.valuesOf e.rhs.head do
      if a ≠ 0 && b ≤ k && (k - b) % a == 0 then
        let k' := (k - b) / a
        if N ≤ k' && !ks.contains k' then ks := ks.push k'
    for k in ks do
      let l := applied e.lhs k
      let r := applied e.rhs (a * k + b)
      let (t₁, i) := table.add l
      let (t₂, j) := t₁.add r
      table := t₂
      cycleEdges := cycleEdges.push { lhs := i, rhs := j, strict := false, proved }
      derived := derived.push <| Json.mkObj [
        ("lhs", l.id), ("rhs", r.id), ("rel", "le"), ("from", toJson e.decl),
        ("status", statusStr proved)]
  -- Edges between values of one function, from monotonicity. Endpoints derived above count too.
  for (e, proved) in fnEdges do
    if e.rel != "mono" && e.rel != "strictMono" then continue
    let strict := e.rel == "strictMono"
    let sorted := (table.valuesOf e.lhs.head).qsort fun x y => x.1 < y.1
    for idx in [1:sorted.size] do
      let (_, i) := sorted[idx-1]!
      let (_, j) := sorted[idx]!
      cycleEdges := cycleEdges.push { lhs := i, rhs := j, strict, proved }
      derived := derived.push <| Json.mkObj [
        ("lhs", table.nodes[i]!.id), ("rhs", table.nodes[j]!.id),
        ("rel", if strict then "lt" else "le"), ("from", toJson e.decl),
        ("status", statusStr proved)]
  -- The order between numerals.
  let nodes := table.nodes
  let lits := (Array.range nodes.size).filterMap fun i => nodes[i]!.lit.map fun v => (v, i)
  let lits := lits.qsort fun x y => x.1 < y.1
  for idx in [1:lits.size] do
    cycleEdges := cycleEdges.push
      { lhs := lits[idx-1]!.2, rhs := lits[idx]!.2, strict := true, proved := true }
  let contradictions := (strictCycles nodes.size cycleEdges).map fun i => nodes[i]!.id
  let mut heads : Array Json := #[]
  for d in nodeDecls do
    let (info, sources') ← (declInfo d.decl).run sources
    sources := sources'
    let (meaning, said') := (meaningOf env d.decl).run said
    said := said'
    heads := heads.push <| Json.mkObj <|
      [("decl", toJson d.decl), ("title", fillTitle d.title #[]), ("kind", d.kind),
        ("meaning", meaning)] ++ info
  -- The files that hold the nodes, each with the text written at its head. A file is a family of
  -- numbers, and that text is what the site says about the family.
  let mut seen : NameSet := {}
  let mut families : Array Json := #[]
  for d in nodeDecls do
    let some mod := env.getModuleFor? d.decl | continue
    if seen.contains mod then continue
    seen := seen.insert mod
    let doc : Json := match getModuleDoc? env mod with
      | some docs => match docs[0]? with
        | some first => Json.str first.doc
        | none => Json.null
      | none => Json.null
    families := families.push <| Json.mkObj [
      ("module", toJson mod), ("file", mod.toString.replace "." "/" ++ ".lean"), ("doc", doc)]
  let mut lemmas : Array Json := #[]
  for lemmaName in lemmaNames.toArray do
    let (info, sources') ← (declInfo lemmaName).run sources
    sources := sources'
    let some c := env.find? lemmaName | continue
    let type ← MetaM.run' do return (← ppExpr c.type).pretty
    lemmas := lemmas.push <| Json.mkObj <| [("decl", toJson lemmaName), ("type", type)] ++
      info.filter fun (k, _) => k != "code"
  let json := Json.mkObj [
    ("lean", Lean.versionString),
    ("lemmas", toJson lemmas),
    ("families", toJson families),
    ("heads", toJson heads),
    ("nodes", toJson (nodes.map (·.toJson titles))),
    ("edges", toJson declared),
    ("derived", toJson derived),
    ("contradictions", toJson contradictions)]
  return { json, states, contradictions }

/-- The whole graph as JSON. -/
def buildGraph : CoreM Json := return (← build).json

/-- Writes the JSON to standard output. -/
def printGraph : CoreM Unit := do
  IO.println (← buildGraph).compress

/-- Fails if the graph breaks a rule: a proof that uses a non-standard axiom, a claim without a
source, or a set of edges that contradict each other. -/
def checkGraph : CoreM Unit := do
  let built ← build
  let mut problems : Array String := #[]
  let mut proved := 0
  let mut claimed := 0
  for (e, status, extra) in built.states do
    match status with
    | "proved" => proved := proved + 1
    | "claimed" =>
      claimed := claimed + 1
      if e.source.isNone then
        problems := problems.push s!"{e.decl} has no proof and no source"
    | _ => problems := problems.push s!"{e.decl} uses non-standard axioms: {extra}"
  for id in built.contradictions do
    problems := problems.push s!"the edges give {id} < {id}"
  unless problems.isEmpty do
    let list := "\n".intercalate problems.toList
    throwError "the comparison graph breaks {problems.size} rule(s):\n{list}"
  IO.println s!"OK: {proved} proved edges, {claimed} claims with a source, no contradiction."

end Googology.Graph
