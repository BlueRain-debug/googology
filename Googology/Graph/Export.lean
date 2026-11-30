import Googology.Graph.Attr

/-!
# グラフの書き出し

登録された頂点と辺を集め、関数の辺と単調性から数の辺を導き、推移閉包を取って JSON にする。

辺の状態は 2 つ。証明が `sorryAx` に依存しなければ `proved`、依存すれば `claimed`。
閉包は「証明済みの辺だけ」と「文献主張も含めた全部」の 2 通りを計算する。
-/

open Lean

namespace Googology.Graph

/-- 2 頂点の間で分かっている関係。 -/
inductive Cmp
  | none | le | lt
  deriving BEq, Inhabited

/-- 2 つの関係をつなぐ。 -/
def Cmp.comp : Cmp → Cmp → Cmp
  | .none, _ | _, .none => .none
  | .le, .le => .le
  | _, _ => .lt

/-- 2 つの関係のうち強い方。 -/
def Cmp.join : Cmp → Cmp → Cmp
  | .lt, _ | _, .lt => .lt
  | .le, _ | _, .le => .le
  | _, _ => .none

/-- 数どうしの辺。`strict` なら `<`、そうでなければ `≤`。 -/
structure NumEdge where
  lhs : Nat
  rhs : Nat
  strict : Bool
  proved : Bool
  /-- 元になった定理。数字どうしの大小では `none`。 -/
  via : Option Name
  deriving Inhabited

/-- 推移閉包。 -/
def closure (n : Nat) (es : Array NumEdge) : Array (Array Cmp) := Id.run do
  let mut m : Array (Array Cmp) := Array.replicate n (Array.replicate n Cmp.none)
  for i in [0:n] do
    m := m.modify i (·.set! i .le)
  for e in es do
    m := m.modify e.lhs fun row => row.set! e.rhs (row[e.rhs]!.join (if e.strict then .lt else .le))
  for k in [0:n] do
    for i in [0:n] do
      let ik := m[i]![k]!
      if ik != .none then
        let rowK := m[k]!
        m := m.modify i fun row => Id.run do
          let mut row := row
          for j in [0:n] do
            row := row.set! j (row[j]!.join (ik.comp rowK[j]!))
          return row
  return m

/-- 端点の表を作りながら番号を振る。 -/
structure Table where
  nodes : Array Endpoint := #[]

def Table.add (t : Table) (e : Endpoint) : Table × Nat :=
  match t.nodes.findIdx? (·.id == e.id) with
  | some i => (t, i)
  | none => ({ nodes := t.nodes.push e }, t.nodes.size)

def applied (f : Endpoint) (k : Nat) : Endpoint :=
  { id := s!"{f.id} {k}", kind := "num", head := f.head, natArg := some k, args := #[toString k] }

/-- 表示名を組み立てる。表示名に `{}` があればそこへ引数を入れ、なければ後ろに括弧で付ける。
引数のない関数では `{}` を `n` にする。 -/
def fillTitle (t : String) (args : Array String) : String :=
  let joined := ", ".intercalate args.toList
  if (t.splitOn "{}").length > 1 then t.replace "{}" (if args.isEmpty then "n" else joined)
  else if args.isEmpty then t
  else s!"{t}({joined})"

def Endpoint.title (titles : Name → Option String) (e : Endpoint) : String :=
  match e.lit, e.head with
  | some k, _ => toString k
  | none, some h => fillTitle ((titles h).getD h.toString) e.args
  | none, none => e.id

def Endpoint.toJson (titles : Name → Option String) (e : Endpoint) : Json :=
  Json.mkObj [
    ("id", e.id), ("kind", e.kind), ("title", e.title titles),
    ("head", match e.head with | some h => Lean.toJson h | none => Json.null),
    ("natArg", match e.natArg with | some k => Lean.toJson k | none => Json.null),
    ("lit", match e.lit with | some k => Lean.toJson k | none => Json.null)]

def statusStr (proved : Bool) : String := if proved then "proved" else "claimed"

/-- ある頂点について、数字による最良の下界と上界を閉包から読む。 -/
def literalBounds (nodes : Array Endpoint) (m : Array (Array Cmp)) (i : Nat) :
    Option (Nat × Bool) × Option (Nat × Bool) := Id.run do
  let mut lo : Option (Nat × Bool) := none
  let mut hi : Option (Nat × Bool) := none
  for j in [0:nodes.size] do
    if let some v := nodes[j]!.lit then
      let below := m[j]![i]!
      if below != .none then
        if lo.all (·.1 < v) then lo := some (v, below == .lt)
      let above := m[i]![j]!
      if above != .none then
        if hi.all (v < ·.1) then hi := some (v, above == .lt)
  return (lo, hi)

def boundJson (b : Option (Nat × Bool)) : Json :=
  match b with
  | some (v, strict) => Json.mkObj [("value", v), ("strict", strict)]
  | none => Json.null

/-- グラフ全体を JSON にする。 -/
def buildGraph : CoreM Json := do
  let env ← getEnv
  let nodeDecls := nodeExt.getState env
  let edgeDecls := edgeExt.getState env
  let titles : Name → Option String := fun n => (nodeDecls.find? (·.decl == n)).map (·.title)
  -- 宣言された辺と、その状態
  let mut table : Table := {}
  let mut declared : Array Json := #[]
  let mut numEdges : Array NumEdge := #[]
  let mut fnEdges : Array (EdgeDecl × Bool) := #[]
  for e in edgeDecls do
    let axioms ← collectAxioms e.decl
    let proved := !axioms.contains ``sorryAx
    declared := declared.push <| Json.mkObj [
      ("decl", toJson e.decl), ("rel", e.rel), ("params", toJson e.params),
      ("lhs", e.lhs.id), ("rhs", e.rhs.id), ("status", statusStr proved),
      ("source", match e.source with | some s => Json.str s | none => Json.null),
      ("axioms", toJson axioms)]
    let (t₁, i) := table.add e.lhs
    let (t₂, j) := t₁.add e.rhs
    table := t₂
    if e.rel == "le" then
      numEdges := numEdges.push { lhs := i, rhs := j, strict := false, proved, via := e.decl }
    else if e.rel == "lt" then
      numEdges := numEdges.push { lhs := i, rhs := j, strict := true, proved, via := e.decl }
    else if e.rel == "eq" then
      numEdges := numEdges.push { lhs := i, rhs := j, strict := false, proved, via := e.decl }
      numEdges := numEdges.push { lhs := j, rhs := i, strict := false, proved, via := e.decl }
    else
      fnEdges := fnEdges.push (e, proved)
  -- 関数の辺から数の辺を導く。宣言済みの端点にだけ当てはめ、連鎖はさせない。
  let declaredNodes := table.nodes
  let mut derived : Array Json := #[]
  for (e, proved) in fnEdges do
    if e.rel != "leFrom" && e.rel != "leAffine" then continue
    let N := e.params[0]!
    let (a, b) := if e.rel == "leAffine" then (e.params[1]!, e.params[2]!) else (1, 0)
    let mut ks : Array Nat := #[]
    for x in declaredNodes do
      if let some k := x.natArg then
        if x.head == e.lhs.head && N ≤ k && !ks.contains k then ks := ks.push k
        if x.head == e.rhs.head && a ≠ 0 && b ≤ k && (k - b) % a == 0 then
          let k' := (k - b) / a
          if N ≤ k' && !ks.contains k' then ks := ks.push k'
    for k in ks do
      let l := applied e.lhs k
      let r := applied e.rhs (a * k + b)
      let (t₁, i) := table.add l
      let (t₂, j) := t₁.add r
      table := t₂
      numEdges := numEdges.push { lhs := i, rhs := j, strict := false, proved, via := e.decl }
      derived := derived.push <| Json.mkObj [
        ("lhs", l.id), ("rhs", r.id), ("rel", "le"), ("from", toJson e.decl),
        ("status", statusStr proved)]
  -- 単調性から、同じ関数の値どうしの辺を導く。上で導いた端点も対象にする。
  for (e, proved) in fnEdges do
    if e.rel != "mono" && e.rel != "strictMono" then continue
    let strict := e.rel == "strictMono"
    let mut vals : Array (Nat × Nat) := #[]
    for i in [0:table.nodes.size] do
      let x := table.nodes[i]!
      if let some k := x.natArg then
        if x.head == e.lhs.head then vals := vals.push (k, i)
    let sorted := vals.qsort fun x y => x.1 < y.1
    for idx in [1:sorted.size] do
      let (_, i) := sorted[idx-1]!
      let (_, j) := sorted[idx]!
      numEdges := numEdges.push { lhs := i, rhs := j, strict, proved, via := e.decl }
      derived := derived.push <| Json.mkObj [
        ("lhs", table.nodes[i]!.id), ("rhs", table.nodes[j]!.id),
        ("rel", if strict then "lt" else "le"), ("from", toJson e.decl),
        ("status", statusStr proved)]
  -- 数字どうしの大小
  let nodes := table.nodes
  let lits := (Array.range nodes.size).filterMap fun i => nodes[i]!.lit.map fun v => (v, i)
  let lits := lits.qsort fun x y => x.1 < y.1
  for idx in [1:lits.size] do
    numEdges := numEdges.push
      { lhs := lits[idx-1]!.2, rhs := lits[idx]!.2, strict := true, proved := true, via := none }
  -- 閉包
  let n := nodes.size
  let mProved := closure n (numEdges.filter (·.proved))
  let mAll := closure n numEdges
  let isNum := fun i => nodes[i]!.kind == "num"
  let mut bounds : Array Json := #[]
  let mut contradictions : Array Json := #[]
  let mut pairs := 0
  let mut settledProved := 0
  let mut settledAll := 0
  for i in [0:n] do
    if isNum i then
      if mAll[i]![i]! == .lt then
        contradictions := contradictions.push (Json.str nodes[i]!.id)
      if nodes[i]!.lit.isNone then
        let (lo, hi) := literalBounds nodes mProved i
        let (lo', hi') := literalBounds nodes mAll i
        bounds := bounds.push <| Json.mkObj [
          ("id", nodes[i]!.id), ("title", nodes[i]!.title titles),
          ("lower", boundJson lo), ("upper", boundJson hi),
          ("lowerWithClaims", boundJson lo'), ("upperWithClaims", boundJson hi')]
      for j in [i+1:n] do
        if isNum j && !(nodes[i]!.lit.isSome && nodes[j]!.lit.isSome) then
          pairs := pairs + 1
          if mProved[i]![j]! != .none || mProved[j]![i]! != .none then
            settledProved := settledProved + 1
          if mAll[i]![j]! != .none || mAll[j]![i]! != .none then
            settledAll := settledAll + 1
  -- 閉包の全体(数どうしで、自分自身と数字どうしを除く)
  let mut order : Array Json := #[]
  for i in [0:n] do
    for j in [0:n] do
      if i != j && isNum i && isNum j && !(nodes[i]!.lit.isSome && nodes[j]!.lit.isSome) then
        let c := mAll[i]![j]!
        if c != .none then
          order := order.push <| Json.mkObj [
            ("lhs", nodes[i]!.id), ("rhs", nodes[j]!.id),
            ("rel", if c == .lt then "lt" else "le"),
            ("status", statusStr (mProved[i]![j]! != .none))]
  return Json.mkObj [
    ("heads", toJson (nodeDecls.map fun d =>
      Json.mkObj [("decl", toJson d.decl), ("title", d.title)])),
    ("nodes", toJson (nodes.map (·.toJson titles))),
    ("edges", toJson declared),
    ("derived", toJson derived),
    ("order", toJson order),
    ("bounds", toJson bounds),
    ("contradictions", toJson contradictions),
    ("stats", Json.mkObj [
      ("pairs", pairs), ("settledProved", settledProved), ("settledWithClaims", settledAll)])]

/-- JSON を標準出力に書く。 -/
def printGraph : CoreM Unit := do
  IO.println (← buildGraph).pretty

end Googology.Graph
