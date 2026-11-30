import Googology.Graph.Attr
import Googology.Notation.Subcubic
import Mathlib.Data.Fin.Pigeonhole

/-!
# Friedman's subcubic graph numbers

Harvey Friedman defined SSCG in his 2006 note *Subcubic Graph Numbers*. The graphs can be
disconnected and can have isolated vertices. His comparison with TREE(3) singles out SSCG(13).
-/

namespace Googology

/-- SSCG(n) is the maximum length of a sequence of finite simple graphs of maximum degree three.
Graph i may have up to i + n vertices, counting from i = 1. No earlier graph may be drawn inside a
later one by replacing its edges with internally disjoint paths. The empty graph is allowed.
Harvey Friedman, FOM 274, *Subcubic Graph Numbers* (2006). -/
@[googol_node "SSCG({})"]
noncomputable def sscg : Fn := fun k => supOf (SubcubicGraph.Admissible k)

/-- Increasing the vertex budget preserves every admissible sequence. -/
@[googol_edge]
theorem sscg_monotone : Monotone sscg := by
  intro k l h
  apply supOf_le
  rintro m ⟨G, bound, bad⟩
  exact le_supOf ⟨G, fun i => (bound i).trans (Nat.add_le_add_left h _), bad⟩

/-- Use edgeless graphs on k + 1, k, …, 0 vertices. Each is too large to inject into the next. -/
theorem le_sscg (k : ℕ) : ((k + 2 : ℕ) : ℕ∞) ≤ sscg k := by
  apply le_supOf
  refine ⟨fun i => .edgeless (k + 1 - i.val), fun i => ?_, ?_⟩
  · change k + 1 - i.val ≤ i.val + 1 + k
    omega
  · rintro i j hij ⟨f, _⟩
    have h : k + 1 - i.val ≤ k + 1 - j.val := Fin.le_of_injective f f.injective
    have := j.isLt
    change i.val < j.val at hij
    omega

/-- A nonempty sequence exists with one extra vertex. -/
@[googol_edge]
theorem one_le_sscg_one : 1 ≤ sscg 1 := (by decide : (1 : ℕ∞) ≤ 3).trans (le_sscg 1)

/-- With three extra vertices, the descending edgeless sequence has length five. -/
@[googol_edge]
theorem five_le_sscg_three : 5 ≤ sscg 3 := le_sscg 3

end Googology
