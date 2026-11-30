import Googology.Notation.Arrow
import Mathlib.Logic.Function.Iterate

namespace Googology

/-- One level of binary arrows iterates the previous level from one. This is the recursion
of Friedman's Aₖ, with A₁(n) = 2n at arrow rank zero. -/
theorem binaryArrow_iterate (r n : ℕ) : arrow 2 (r + 1) n = (arrow 2 r)^[n] 1 := by
  induction n with
  | zero => simp [arrow]
  | succ n ih => rw [Function.iterate_succ_apply', ← ih, arrow]

private theorem binary_inflates (r : ℕ) : ∀ n, 0 < n → n < arrow 2 r n := by
  induction r with
  | zero => intro n hn; rw [arrow]; omega
  | succ r ih =>
    suffices h : ∀ n, n < arrow 2 (r + 1) n from fun n _ => h n
    intro n
    induction n with
    | zero => simp [arrow]
    | succ n prev =>
      rw [arrow]
      exact lt_of_le_of_lt prev (ih _ (by omega))

theorem binaryArrow_strict (r : ℕ) : StrictMono (arrow 2 r) := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases r with
  | zero => simp only [arrow]; omega
  | succ r =>
    rw [show arrow 2 (r + 1) (n + 1) = arrow 2 r (arrow 2 (r + 1) n) by rw [arrow]]
    apply binary_inflates
    cases n with
    | zero => simp [arrow]
    | succ n => exact lt_trans (by omega : 0 < n + 1) (binary_inflates (r + 1) _ (by omega))

theorem binaryArrow_rank_mono (n : ℕ) : Monotone (fun r => arrow 2 r n) := by
  apply monotone_nat_of_le_succ
  intro r
  cases n with
  | zero => cases r <;> simp [arrow]
  | succ n =>
    rw [show arrow 2 (r + 1) (n + 1) = arrow 2 r (arrow 2 (r + 1) n) by rw [arrow]]
    apply (binaryArrow_strict r).monotone
    cases n with
    | zero => simp [arrow]
    | succ n => exact binary_inflates (r + 1) _ (by omega)

end Googology
