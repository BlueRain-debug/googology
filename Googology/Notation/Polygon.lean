import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Ring.Parity

/-!
# Polygon notation (Steinhaus–Moser notation)

`n` inside a triangle is `n ^ n`. `n` inside a polygon with `k + 1` sides is `n` inside `n` nested
polygons with `k` sides.
-/

namespace Googology

/-- `polygon k n` is `n` inside a polygon with `k + 3` sides. -/
def polygon : ℕ → ℕ → ℕ
  | 0, n => n ^ n
  | k + 1, n => (polygon k)^[n] n

/-- Every polygon sends a positive even input to another positive even number. -/
theorem polygon_pos_even (k : ℕ) :
    ∀ n : ℕ, 0 < n ∧ Even n → 0 < polygon k n ∧ Even (polygon k n) := by
  induction k with
  | zero =>
    intro n h
    exact ⟨Nat.pow_pos h.1, h.2.pow_of_ne_zero (ne_of_gt h.1)⟩
  | succ k ih =>
    intro n h
    have iter (m : ℕ) : 0 < (polygon k)^[m] n ∧ Even ((polygon k)^[m] n) := by
      induction m with
      | zero => exact h
      | succ m hm =>
        rw [Function.iterate_succ_apply']
        exact ih _ hm
    exact iter n

end Googology
