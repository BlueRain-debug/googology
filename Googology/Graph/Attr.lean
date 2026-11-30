import Googology.Graph.Basic
import Mathlib.Order.Monotone.Defs
import Lean

/-!
# Registering nodes and edges

* `@[googol_node "title"]` registers a definition of type `Num` or `Fn` as a node.
* `@[googol_edge]` registers a theorem as an edge. Its statement must have one of these shapes:
  `a ≤ b`, `a < b`, `a = b`, `a ≥ b`, `a > b` (`a`, `b` numbers),
  `Fn.LeFrom N f g`, `Fn.LeAffine N a b f g` (`f`, `g` functions; `N`, `a`, `b` numerals),
  `Fn.EventuallyLT f g`, `Monotone f`, `StrictMono f`, `Fn.AllFinite f`, or `a ≠ ⊤`.
  An endpoint is a registered node, a registered node applied to arguments, or a natural-number
  numeral.
  `@[googol_edge "source"]` records where the statement comes from.

A theorem of any other shape is rejected when it is registered. This keeps the graph
machine-readable.
-/

open Lean Meta

namespace Googology.Graph

/-- An endpoint of an edge. -/
structure Endpoint where
  /-- The string that identifies the endpoint. -/
  id : String
  /-- `"num"` or `"fn"`. -/
  kind : String
  /-- The declaration of the registered node. `none` for a numeral. -/
  head : Option Name := none
  /-- The numeral, when the node is applied to a single natural-number numeral. -/
  natArg : Option Nat := none
  /-- The value, when the endpoint is a natural-number numeral. -/
  lit : Option Nat := none
  /-- The arguments given to the node, as strings. Used to build the title. -/
  args : Array String := #[]
  deriving Inhabited, BEq

structure NodeDecl where
  decl : Name
  title : String
  /-- `"num"` or `"fn"`. -/
  kind : String
  deriving Inhabited

structure EdgeDecl where
  decl : Name
  /-- One of `"le"`, `"lt"`, `"eq"`, `"leFrom"`, `"leAffine"`, `"eventuallyLt"`, `"mono"`, `"strictMono"`, `"finite"`.
  A property repeats its endpoint in `lhs` and `rhs`. -/
  rel : String
  /-- `#[N]` for `leFrom`, `#[N, a, b]` for `leAffine`. -/
  params : Array Nat := #[]
  lhs : Endpoint
  rhs : Endpoint
  source : Option String := none
  deriving Inhabited

/-- The registered nodes, in the order they were registered, and their names for lookup. -/
structure NodeState where
  decls : Array NodeDecl := #[]
  names : NameSet := {}
  deriving Inhabited

def NodeState.add (s : NodeState) (d : NodeDecl) : NodeState :=
  { decls := s.decls.push d, names := s.names.insert d.decl }

initialize nodeExt : SimplePersistentEnvExtension NodeDecl NodeState ←
  registerSimplePersistentEnvExtension {
    addEntryFn := NodeState.add
    addImportedFn := fun ass => ass.foldl (fun s ds => ds.foldl NodeState.add s) {}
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

/-- Reads a numeral of `ℕ∞` (both `(5 : ℕ∞)` and `((5 : ℕ) : ℕ∞)`). -/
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
    else throwError "the endpoint {e} has neither type Num nor type Fn"
  if kind == "num" then
    if let some k := enatLit? e then
      return { id := toString k, kind, lit := some k }
  let some head := e.getAppFn.constName?
    | throwError "the endpoint {e} must be a registered node, possibly applied to arguments"
  unless (nodeExt.getState (← getEnv)).names.contains head do
    throwError "{head} is not registered as a googol_node"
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
  | none => throwError "{what} must be a numeral: {e}"

def parseEdge (decl : Name) (type : Expr) (source : Option String) : MetaM EdgeDecl := do
  let type ← instantiateMVars type
  let num (rel : String) (a b : Expr) : MetaM EdgeDecl := do
    let lhs ← parseEndpoint a
    let rhs ← parseEndpoint b
    unless lhs.kind == "num" && rhs.kind == "num" do
      throwError "an edge ≤, < or = must be between numbers"
    return { decl, rel, lhs, rhs, source }
  let fn (rel : String) (params : Array Nat) (f g : Expr) : MetaM EdgeDecl := do
    let lhs ← parseEndpoint f
    let rhs ← parseEndpoint g
    unless lhs.kind == "fn" && rhs.kind == "fn" do
      throwError "a function comparison must be between functions"
    return { decl, rel, params, lhs, rhs, source }
  let prop (rel : String) (f : Expr) : MetaM EdgeDecl := do
    let e ← parseEndpoint f
    unless e.kind == "fn" do
      throwError "this property must be about a registered function"
    return { decl, rel, lhs := e, rhs := e, source }
  match_expr type with
  | Ne _ a top =>
    unless top.isAppOf ``Top.top do throwError "a finiteness theorem must have the form a ≠ ⊤"
    let lhs ← parseEndpoint a
    unless lhs.kind == "num" do throwError "a ≠ ⊤ must be about a number"
    return { decl, rel := "finite", lhs, rhs := lhs, source }
  | Googology.Fn.AllFinite f => prop "finite" f
  | Monotone _ _ _ _ f => prop "mono" f
  | StrictMono _ _ _ _ f => prop "strictMono" f
  | LE.le _ _ a b => num "le" a b
  | LT.lt _ _ a b => num "lt" a b
  | GE.ge _ _ a b => num "le" b a
  | GT.gt _ _ a b => num "lt" b a
  | Eq _ a b => num "eq" a b
  | Googology.Fn.LeFrom N f g => fn "leFrom" #[← natParam "the threshold" N] f g
  | Googology.Fn.EventuallyLT f g => fn "eventuallyLt" #[] f g
  | Googology.Fn.LeAffine N a b f g =>
    fn "leAffine" #[← natParam "the threshold" N, ← natParam "the coefficient" a,
      ← natParam "the constant" b] f g
  | _ => throwError "the statement of a googol_edge must have one of the shapes a ≤ b, a < b, \
      a = b, Fn.LeFrom N f g, Fn.LeAffine N a b f g, Fn.EventuallyLT f g, Monotone f, StrictMono f, a ≠ ⊤, Fn.AllFinite f"

syntax (name := googol_node) "googol_node " str : attr
syntax (name := googol_edge) "googol_edge" (ppSpace str)? : attr

initialize registerBuiltinAttribute {
  name := `googol_node
  descr := "registers a node of the comparison graph"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do throwError "googol_node can only be used as a global attribute"
    let `(attr| googol_node $title:str) := stx | Elab.throwUnsupportedSyntax
    let info ← getConstInfo decl
    let kind ← MetaM.run' do
      if ← isNumType info.type then return "num"
      else if ← isFnType info.type then return "fn"
      else throwError "{decl} has neither type Num nor type Fn"
    modifyEnv (nodeExt.addEntry · { decl, title := title.getString, kind })
}

initialize registerBuiltinAttribute {
  name := `googol_edge
  descr := "registers an edge of the comparison graph"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do throwError "googol_edge can only be used as a global attribute"
    let source ← match stx with
      | `(attr| googol_edge $s:str) => pure (some s.getString)
      | `(attr| googol_edge) => pure none
      | _ => Elab.throwUnsupportedSyntax
    let info ← getConstInfo decl
    let edge ← MetaM.run' <| parseEdge decl info.type source
    modifyEnv (edgeExt.addEntry · edge)
}

end Googology.Graph
