import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Set.Card

/-!
# Homeomorphic embeddings of finite simple subcubic graphs

Each edge of the source is drawn as a simple path. Path interiors avoid all images of vertices
and are disjoint from the interiors of other paths. An undirected edge is indexed once, by its
endpoints in increasing order of their vertex numbers.
-/

namespace Googology

structure SubcubicGraph where
  size : ℕ
  graph : SimpleGraph (Fin size)
  subcubic : ∀ v, (graph.neighborSet v).ncard ≤ 3

namespace SubcubicGraph

abbrev Edge (G : SubcubicGraph) :=
  {e : Fin G.size × Fin G.size // e.1 < e.2 ∧ G.graph.Adj e.1 e.2}

def Embeds (G H : SubcubicGraph) : Prop :=
  ∃ (f : Fin G.size ↪ Fin H.size)
    (path : (e : G.Edge) → H.graph.Walk (f e.val.1) (f e.val.2)),
    (∀ e, (path e).IsPath) ∧
    (∀ e v, f v ∈ (path e).support → v = e.val.1 ∨ v = e.val.2) ∧
    (∀ e d, e ≠ d → ∀ v, v ∈ (path e).support → v ∈ (path d).support → v ∈ Set.range f)

def Admissible (k m : ℕ) : Prop :=
  ∃ G : Fin m → SubcubicGraph, (∀ i, (G i).size ≤ i.val + 1 + k) ∧
    ∀ i j, i < j → ¬ (G i).Embeds (G j)

def edgeless (n : ℕ) : SubcubicGraph where
  size := n
  graph := ⊥
  subcubic := by simp

end SubcubicGraph
end Googology
