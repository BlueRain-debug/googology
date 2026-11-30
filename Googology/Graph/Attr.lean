import Googology.Graph.Basic
import Mathlib.Order.Monotone.Defs
import Lean

/-!
# 頂点と辺の登録

* `@[googol_node "表示名"]` は、型が `Num` か `Fn` の定義を頂点として登録する。
* `@[googol_edge]` は、定理を辺として登録する。言明は次のどれかの形でなければならない。
  `a ≤ b`、`a < b`、`a = b`、`a ≥ b`、`a > b`(`a`、`b` は数)、
  `Fn.LeFrom N f g`、`Fn.LeAffine N a b f g`(`f`、`g` は関数、`N`、`a`、`b` は数字)、
  `Monotone f`、`StrictMono f`(`f` は関数)。
  端点は、登録済みの頂点、登録済みの頂点に引数を与えたもの、自然数の数字のどれか。
  `@[googol_edge "出典"]` と書くと出典が記録される。

形が合わない定理は登録時にエラーになる。グラフを機械で読める形に保つためである。
-/

open Lean Meta

namespace Googology.Graph

/-- 辺の端点。 -/
structure Endpoint where
  /-- 同一性の判定に使う文字列。 -/
  id : String
  /-- `"num"` か `"fn"`。 -/
  kind : String
  /-- 登録済みの頂点の宣言名。数字の端点では `none`。 -/
  head : Option Name := none
  /-- 頂点を自然数の数字 1 つに適用した場合の、その数字。 -/
  natArg : Option Nat := none
  /-- 端点が自然数の数字である場合の、その値。 -/
  lit : Option Nat := none
  /-- 頂点に与えた引数を文字列にしたもの。表示名を組み立てるのに使う。 -/
  args : Array String := #[]
  deriving Inhabited, BEq

structure NodeDecl where
  decl : Name
  title : String
  deriving Inhabited

structure EdgeDecl where
  decl : Name
  /-- `"le"`、`"lt"`、`"eq"`、`"leFrom"`、`"leAffine"`、`"mono"`、`"strictMono"` のどれか。
  `mono` と `strictMono` では `lhs` と `rhs` が同じ関数になる。 -/
  rel : String
  /-- `leFrom` では `#[N]`、`leAffine` では `#[N, a, b]`。 -/
  params : Array Nat := #[]
  lhs : Endpoint
  rhs : Endpoint
  source : Option String := none
  deriving Inhabited

initialize nodeExt : SimplePersistentEnvExtension NodeDecl (Array NodeDecl) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun ass => ass.foldl (· ++ ·) #[]
  }

initialize edgeExt : SimplePersistentEnvExtension EdgeDecl (Array EdgeDecl) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun ass => ass.foldl (· ++ ·) #[]
  }

def isNumType (t : Expr) : MetaM Bool := do
  return (← whnfR t).isConstOf ``ENat

def isFnType (t : Expr) : MetaM Bool := do
  match ← whnfR t with
  | .forallE _ d b _ =>
    if d.isConstOf ``Nat && !b.hasLooseBVars then isNumType b else return false
  | _ => return false

/-- `ℕ∞` の数字(`(5 : ℕ∞)` と `((5 : ℕ) : ℕ∞)` の両方)を読む。 -/
def enatLit? (e : Expr) : Option Nat :=
  match e.nat? with
  | some k => some k
  | none => if e.isAppOfArity ``Nat.cast 3 then e.appArg!.nat? else none

def parseEndpoint (e : Expr) : MetaM Endpoint := do
  let e ← instantiateMVars e
  let ty ← inferType e
  let kind ←
    if ← isNumType ty then pure "num"
    else if ← isFnType ty then pure "fn"
    else throwError "端点 {e} の型が Num でも Fn でもありません"
  if kind == "num" then
    if let some k := enatLit? e then
      return { id := toString k, kind, lit := some k }
  let some head := e.getAppFn.constName?
    | throwError "端点 {e} は、登録済みの頂点か、それに引数を与えたものでなければなりません"
  unless (nodeExt.getState (← getEnv)).any (·.decl == head) do
    throwError "{head} は googol_node として登録されていません"
  let args := e.getAppArgs
  let natArg := if args.size == 1 then args[0]!.nat? else none
  let argStrs := args.map fun a => match a.nat? with
    | some k => toString k
    | none => "(" ++ toString a ++ ")"
  let id := argStrs.foldl (fun acc a => acc ++ " " ++ a) head.toString
  return { id, kind, head := some head, natArg, args := argStrs }

def natParam (what : String) (e : Expr) : MetaM Nat := do
  match (← instantiateMVars e).nat? with
  | some k => pure k
  | none => throwError "{what} は数字でなければなりません: {e}"

def parseEdge (decl : Name) (type : Expr) (source : Option String) : MetaM EdgeDecl := do
  let type ← instantiateMVars type
  let num (rel : String) (a b : Expr) : MetaM EdgeDecl := do
    let lhs ← parseEndpoint a
    let rhs ← parseEndpoint b
    unless lhs.kind == "num" && rhs.kind == "num" do
      throwError "≤、<、= の辺は数どうしでなければなりません"
    return { decl, rel, lhs, rhs, source }
  let fn (rel : String) (params : Array Nat) (f g : Expr) : MetaM EdgeDecl := do
    let lhs ← parseEndpoint f
    let rhs ← parseEndpoint g
    unless lhs.kind == "fn" && rhs.kind == "fn" do
      throwError "LeFrom、LeAffine の辺は関数どうしでなければなりません"
    return { decl, rel, params, lhs, rhs, source }
  let prop (rel : String) (f : Expr) : MetaM EdgeDecl := do
    let e ← parseEndpoint f
    unless e.kind == "fn" do throwError "Monotone、StrictMono の辺は関数についてでなければなりません"
    return { decl, rel, lhs := e, rhs := e, source }
  match_expr type with
  | Monotone _ _ _ _ f => prop "mono" f
  | StrictMono _ _ _ _ f => prop "strictMono" f
  | LE.le _ _ a b => num "le" a b
  | LT.lt _ _ a b => num "lt" a b
  | GE.ge _ _ a b => num "le" b a
  | GT.gt _ _ a b => num "lt" b a
  | Eq _ a b => num "eq" a b
  | Googology.Fn.LeFrom N f g => fn "leFrom" #[← natParam "閾値" N] f g
  | Googology.Fn.LeAffine N a b f g =>
    fn "leAffine" #[← natParam "閾値" N, ← natParam "係数" a, ← natParam "定数" b] f g
  | _ => throwError "googol_edge の言明は a ≤ b、a < b、a = b、Fn.LeFrom N f g、\
      Fn.LeAffine N a b f g、Monotone f、StrictMono f のどれかの形でなければなりません"

syntax (name := googol_node) "googol_node " str : attr
syntax (name := googol_edge) "googol_edge" (ppSpace str)? : attr

initialize registerBuiltinAttribute {
  name := `googol_node
  descr := "比較グラフの頂点として登録する"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do throwError "googol_node は大域的な属性としてだけ使えます"
    let `(attr| googol_node $title:str) := stx | Elab.throwUnsupportedSyntax
    let info ← getConstInfo decl
    let ok ← MetaM.run' <| forallTelescope info.type fun _ body => do
      return (← isNumType body) || (← isFnType body)
    unless ok do throwError "{decl} の型が Num でも Fn でもありません"
    modifyEnv (nodeExt.addEntry · { decl, title := title.getString })
}

initialize registerBuiltinAttribute {
  name := `googol_edge
  descr := "比較グラフの辺として登録する"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do throwError "googol_edge は大域的な属性としてだけ使えます"
    let source ← match stx with
      | `(attr| googol_edge $s:str) => pure (some s.getString)
      | `(attr| googol_edge) => pure none
      | _ => Elab.throwUnsupportedSyntax
    let info ← getConstInfo decl
    let edge ← MetaM.run' <| parseEdge decl info.type source
    modifyEnv (edgeExt.addEntry · edge)
}

end Googology.Graph
