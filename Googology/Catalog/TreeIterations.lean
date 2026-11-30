import Googology.Catalog.WeakTree
import Googology.Catalog.Subcubic
import Googology.Catalog.Arrow
import Mathlib.Logic.Function.Iterate

/-!
# Iterated tree and subcubic bounds

Goucher gives explicit witness lengths on both sides of TREE(3).
-/

namespace Googology

/-- Iterate a length function on extended naturals. An unbounded intermediate length or an
infinite requested number of iterations gives ⊤. Finite inputs use ordinary function iteration. -/
noncomputable def iterateLength (f : Fn) (times start : Num) : Num :=
  let step : Num → Num := ENat.recTopCoe (C := fun _ => Num) ⊤ f
  ENat.recTopCoe (C := fun _ => Num) ⊤ (fun k => step^[k] start) times

/-- Set f(n) to the result of applying the weak, one-label tree function n times starting at
7. Theorem 1 of Goucher's Fast-growing functions revisited places f applied five times to 8
below the three-label tree number. The superscripts in the source count iterations. -/
@[googol_node "Goucher’s iterated weak-tree bound"]
noncomputable def goucherTreeBound : Num := (fun n => iterateLength weakTree n 7)^[5] 8

/-- Start at 3 and apply labelled TREE exactly TREE(TREE(3)) times. Goucher's Theorem 4
gives this explicit lower bound for SSCG(3). The inner superscript 2 means two
applications of TREE as well. -/
@[googol_node "Goucher’s iterated TREE bound for SSCG(3)"]
noncomputable def goucherGraphBound : Num := iterateLength tree (iterateLength tree 2 3) 3

/-- The simple subcubic graph sequence cited in the proof of Goucher's Theorem 4 has
2^(3·2^95) − 9 members and fits the budget for SSCG(2). -/
@[googol_node "Goucher’s SSCG(2) witness length"]
def subcubicSequenceBound : Num := ((2 ^ (3 * 2 ^ 95) - 9 : ℕ) : ℕ∞)

@[googol_edge] theorem subcubicSequenceBound_finite : subcubicSequenceBound ≠ ⊤ := ENat.natCast_ne_top _

@[googol_edge] theorem googol_lt_subcubicSequenceBound : googol < subcubicSequenceBound := by
  have compare {a b n : ℕ} (h : a + 9 < 2 ^ b) (hb : b ≤ n) : (a : ℕ∞) < ((2 ^ n - 9 : ℕ) : ℕ∞) := by
    have := h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    exact Nat.cast_lt.mpr (by omega)
  exact compare (a := 10 ^ 100) (b := 400) (n := 3 * 2 ^ 95) (by decide) (by decide)

end Googology
