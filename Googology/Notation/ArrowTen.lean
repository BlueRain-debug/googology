import Googology.Notation.Arrow

/-!
# Arrows with base ten against arrows with base three

`10 ↑ᵏ w` lies between `3 ↑ᵏ w` and `3 ↑ᵏ (w + 1)` once there are at least two arrows: a larger base
is worth less than one more step. The exponents stay variables throughout, so nothing here asks
Lean to compute a large power.
-/

namespace Googology

theorem arrow_succ_zero (a k : ℕ) : arrow a (k + 1) 0 = 1 := by simp [arrow]

theorem arrow_succ_succ (a k w : ℕ) :
    arrow a (k + 1) (w + 1) = arrow a k (arrow a (k + 1) w) := by simp [arrow]

/-- `10↑↑(w + 1) = 10 ^ (10↑↑w)`. -/
theorem arrow_ten_two_succ (w : ℕ) : arrow 10 2 (w + 1) = 10 ^ arrow 10 2 w := by
  rw [arrow_succ_succ, arrow_one]

/-- Base three is at most base ten, with the same arrows and the same argument. -/
theorem arrow3_le_arrow_ten : ∀ k w, arrow3 k w ≤ arrow 10 k w
  | 0, w => by simp [arrow]; omega
  | k + 1, 0 => by simp [arrow]
  | k + 1, w + 1 => by
    rw [arrow3_succ_succ, arrow_succ_succ]
    exact (arrow3_mono k (arrow3_le_arrow_ten (k + 1) w)).trans (arrow3_le_arrow_ten k _)

theorem one_le_arrow_ten (k w : ℕ) : 1 ≤ arrow 10 (k + 1) w :=
  (Nat.le_add_left 1 w).trans ((succ_le_arrow3_succ k w).trans (arrow3_le_arrow_ten (k + 1) w))

/-- `3↑↑w < 10↑↑w` from `w = 1` on. -/
theorem arrow3_two_lt_arrow_ten (w : ℕ) : arrow3 2 (w + 1) < arrow 10 2 (w + 1) := by
  rw [arrow3_two_succ, arrow_ten_two_succ]
  have h1 : 1 ≤ arrow3 2 w := (Nat.le_add_left 1 w).trans (succ_le_arrow3_succ 1 w)
  exact (Nat.pow_lt_pow_left (by decide) (Nat.pos_iff_ne_zero.mp h1)).trans_le
    (Nat.pow_le_pow_right (by decide) (arrow3_le_arrow_ten 2 w))

/-- `3 * 10 ^ N + 1 ≤ 3 ^ e` when `3 * N + 1 ≤ e` and `N ≠ 0`, since `10 < 27 = 3 ^ 3`. -/
theorem three_mul_ten_pow_succ_le {N e : ℕ} (hN : N ≠ 0) (he : 3 * N + 1 ≤ e) :
    3 * 10 ^ N + 1 ≤ 3 ^ e := by
  have h1 : 10 ^ N < 27 ^ N := Nat.pow_lt_pow_left (by decide) hN
  have h2 : 3 * 27 ^ N = 3 ^ (3 * N + 1) := by
    rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ← pow_mul]
    exact (pow_succ' 3 (3 * N)).symm
  have h3 : 3 ^ (3 * N + 1) ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) he
  omega

/-- `3 * 10↑↑w + 1 ≤ 3↑↑(w + 1)` from `w = 2` on. -/
theorem three_mul_arrow_ten_two_succ_le : ∀ w, 3 * arrow 10 2 (w + 2) + 1 ≤ arrow3 2 (w + 3)
  | 0 => by
    rw [show (0 + 2 : ℕ) = 0 + 1 + 1 from rfl, arrow_ten_two_succ, arrow_ten_two_succ,
      arrow_succ_zero, arrow3_two_three]
    norm_num
  | w + 1 => by
    rw [show w + 1 + 2 = (w + 2) + 1 from rfl, show w + 1 + 3 = (w + 3) + 1 from rfl,
      arrow_ten_two_succ, arrow3_two_succ]
    exact three_mul_ten_pow_succ_le (Nat.pos_iff_ne_zero.mp (one_le_arrow_ten 1 (w + 2)))
      (three_mul_arrow_ten_two_succ_le w)

/-- Twice `10 ↑ᵏ w` is at most `3 ↑ᵏ (w + 1)`, for at least two arrows. -/
theorem two_mul_arrow_ten_le : ∀ k w, 2 * arrow 10 (k + 2) w ≤ arrow3 (k + 2) (w + 1)
  | 0, 0 => by rw [arrow_succ_zero, arrow3_one_arg]; norm_num
  | 0, 1 => by
    rw [show (1 : ℕ) = 0 + 1 from rfl, arrow_ten_two_succ, arrow_succ_zero,
      show (0 + 1 + 1 : ℕ) = 1 + 1 from rfl, arrow3_two_succ, arrow3_one_arg]
    norm_num
  | 0, w + 2 => by
    have h := three_mul_arrow_ten_two_succ_le w
    have : arrow3 (0 + 2) (w + 2 + 1) = arrow3 2 (w + 3) := rfl
    rw [this]
    have : arrow 10 (0 + 2) (w + 2) = arrow 10 2 (w + 2) := rfl
    rw [this]
    omega
  | k + 1, 0 => by
    rw [arrow_succ_zero, arrow3_one_arg]; norm_num
  | k + 1, w + 1 => by
    rw [show k + 1 + 2 = (k + 2) + 1 from rfl, arrow_succ_succ, arrow3_succ_succ]
    have hx : 1 ≤ arrow 10 (k + 2 + 1) w := one_le_arrow_ten (k + 2) w
    have ih := two_mul_arrow_ten_le (k + 1) w
    rw [show k + 1 + 2 = (k + 2) + 1 from rfl] at ih
    exact (two_mul_arrow_ten_le k _).trans (arrow3_mono (k + 2) (by omega))

/-- `10 ↑ᵏ w < 3 ↑ᵏ (w + 1)`, for at least two arrows. -/
theorem arrow_ten_lt_arrow3_succ (k w : ℕ) : arrow 10 (k + 2) w < arrow3 (k + 2) (w + 1) := by
  have h := two_mul_arrow_ten_le k w
  have hx : 1 ≤ arrow 10 (k + 2) w := one_le_arrow_ten (k + 1) w
  omega

end Googology
