import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Order.Monotone.Basic

/-!
# 矢印表記とグラハム数列

`arrow a n b = a ↑ⁿ b`。`n = 0` は積とするので、`arrow a 1 b = a ^ b` になる。
底が 3 の場合について、比較に使う初等的な不等式をそろえる。
-/

namespace Googology

/-- `arrow a n b = a ↑ⁿ b`。`n = 0` は `a * b`。 -/
def arrow (a : ℕ) : ℕ → ℕ → ℕ
  | 0, b => a * b
  | _ + 1, 0 => 1
  | n + 1, b + 1 => arrow a n (arrow a (n + 1) b)

theorem arrow_one (a b : ℕ) : arrow a 1 b = a ^ b := by
  induction b with
  | zero => simp [arrow]
  | succ b ih => simp [arrow, ih, Nat.pow_succ, Nat.mul_comm]

/-- `arrow3 m y = 3 ↑ᵐ y`。 -/
abbrev arrow3 (m y : ℕ) : ℕ := arrow 3 m y

@[simp] theorem arrow3_zero (y : ℕ) : arrow3 0 y = 3 * y := by simp [arrow3, arrow]
@[simp] theorem arrow3_succ_zero (m : ℕ) : arrow3 (m + 1) 0 = 1 := by simp [arrow3, arrow]

theorem arrow3_succ_succ (m y : ℕ) : arrow3 (m + 1) (y + 1) = arrow3 m (arrow3 (m + 1) y) := by
  simp [arrow3, arrow]

theorem arrow3_one (y : ℕ) : arrow3 1 y = 3 ^ y := arrow_one 3 y

theorem three_mul_le_arrow3 : ∀ k w, 3 * w ≤ arrow3 k w
  | 0, w => by simp
  | k + 1, 0 => by simp
  | k + 1, w + 1 => by
    rw [arrow3_succ_succ]
    have h1 := three_mul_le_arrow3 k (arrow3 (k + 1) w)
    have h2 := three_mul_le_arrow3 (k + 1) w
    have h3 : 1 ≤ arrow3 (k + 1) w := by
      cases w with
      | zero => simp
      | succ w => have := three_mul_le_arrow3 (k + 1) w; omega
    omega

theorem succ_le_arrow3_succ (k w : ℕ) : w + 1 ≤ arrow3 (k + 1) w := by
  cases w with
  | zero => simp
  | succ w => have := three_mul_le_arrow3 (k + 1) (w + 1); omega

/-- 引数について単調。 -/
theorem arrow3_mono : ∀ k, Monotone (arrow3 k)
  | 0 => fun x y h => by simp; omega
  | k + 1 => by
    apply monotone_nat_of_le_succ
    intro w
    rw [arrow3_succ_succ]
    have := three_mul_le_arrow3 k (arrow3 (k + 1) w)
    omega

/-- 矢印が 1 本以上なら、引数について狭義単調。 -/
theorem arrow3_strictMono (k : ℕ) : StrictMono (arrow3 (k + 1)) := by
  apply strictMono_nat_of_lt_succ
  intro w
  rw [arrow3_succ_succ]
  have h1 := three_mul_le_arrow3 k (arrow3 (k + 1) w)
  have h2 := succ_le_arrow3_succ k w
  omega

theorem arrow3_one_arg : ∀ k, arrow3 k 1 = 3
  | 0 => by simp
  | k + 1 => by
    rw [show (1 : ℕ) = 0 + 1 from rfl, arrow3_succ_succ, arrow3_succ_zero]
    exact arrow3_one_arg k

theorem arrow3_succ_three (x : ℕ) : arrow3 (x + 1) 3 = arrow3 x (arrow3 x 3) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, arrow3_succ_succ, show (2 : ℕ) = 1 + 1 from rfl,
    arrow3_succ_succ, arrow3_one_arg]

theorem arrow3_level_succ_le (k w : ℕ) (hw : 1 ≤ w) : arrow3 k w ≤ arrow3 (k + 1) w := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  rw [arrow3_succ_succ]
  exact arrow3_mono k (succ_le_arrow3_succ k v)

/-- 矢印の本数について単調(引数が 1 以上のとき)。 -/
theorem arrow3_level_mono {k k' w : ℕ} (h : k ≤ k') (hw : 1 ≤ w) : arrow3 k w ≤ arrow3 k' w := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (arrow3_level_succ_le _ _ hw)

theorem arrow3_two_succ (w : ℕ) : arrow3 2 (w + 1) = 3 ^ (arrow3 2 w) := by
  rw [arrow3_succ_succ, arrow3_one]

theorem arrow3_two_three : arrow3 2 3 = 7625597484987 := by
  rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, arrow3_two_succ, arrow3_two_succ, arrow3_one_arg]
  norm_num

/-- `n < 10 ^ n`。指数を変数のまま述べておくと、巨大な冪を計算せずに使える。 -/
theorem lt_ten_pow_self (n : ℕ) : n < 10 ^ n := Nat.lt_pow_self (by decide)

/-- 指数が 301 以上なら、3 の冪はグーゴルの 3 倍以上。 -/
theorem three_mul_googol_le_pow {e : ℕ} (he : 3 * 100 + 1 ≤ e) : 3 * 10 ^ 100 ≤ 3 ^ e :=
  calc 3 * 10 ^ 100 ≤ 3 * 27 ^ 100 :=
        Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by decide) 100)
    _ = 3 ^ (3 * 100 + 1) := by
        rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ← pow_mul]
        exact (pow_succ' 3 (3 * 100)).symm
    _ ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) he

/-- `3 ↑↑ 4` は、グーゴルの 3 倍以上。 -/
theorem three_mul_googol_le : 3 * 10 ^ 100 ≤ arrow3 2 4 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, arrow3_two_succ]
  apply three_mul_googol_le_pow
  rw [arrow3_two_three]
  decide

/-- `3 * N ≤ 3 ↑↑ 4` なら `10 ^ N < 3 ↑↑ 5`。 -/
theorem ten_pow_lt_arrow3_two_five {N : ℕ} (hN : N ≠ 0) (h : 3 * N ≤ arrow3 2 4) :
    10 ^ N < arrow3 2 5 := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, arrow3_two_succ]
  calc 10 ^ N < 27 ^ N := Nat.pow_lt_pow_left (by decide) hN
    _ = 3 ^ (3 * N) := by rw [pow_mul]; norm_num
    _ ≤ 3 ^ arrow3 2 4 := Nat.pow_le_pow_right (by decide) h

/-- `n + 9 ≤ 3 ↑ⁿ 3`。 -/
theorem add_nine_le_arrow3_three : ∀ n, n + 9 ≤ arrow3 n 3
  | 0 => by simp
  | n + 1 => by
    rw [arrow3_succ_three]
    have h1 := three_mul_le_arrow3 n (arrow3 n 3)
    have h2 := add_nine_le_arrow3_three n
    omega

/-! ## グラハム数列 -/

/-- `g₀ = 4`、`g_{k+1} = 3 ↑^{g_k} 3`。 -/
def grahamSeq : ℕ → ℕ
  | 0 => 4
  | k + 1 => arrow 3 (grahamSeq k) 3

theorem grahamSeq_zero : grahamSeq 0 = 4 := rfl

theorem grahamSeq_succ (k : ℕ) : grahamSeq (k + 1) = arrow3 (grahamSeq k) 3 := rfl

theorem grahamSeq_one : grahamSeq 1 = arrow3 4 3 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, grahamSeq_succ, grahamSeq_zero]

theorem grahamSeq_strictMono : StrictMono grahamSeq := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [grahamSeq_succ]
  have := add_nine_le_arrow3_three (grahamSeq k)
  omega

end Googology
