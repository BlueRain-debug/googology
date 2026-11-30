import Mathlib.Order.Iterate
import Googology.Notation.Arrow
import Googology.Notation.Polygon

/-!
# Polygons: how they grow

The first half collects the order properties of `polygon`. The second half compares polygons with
towers of threes: a triangle adds one level to a tower, so a square adds about `n` levels, and a
pentagon moves from tetration to pentation.

These lemmas live in a file of their own so that `Googology.Notation.Polygon`, which holds the
definition, keeps its imports and the definition is elaborated exactly as before.
-/

namespace Googology

theorem polygon_zero (n : ℕ) : polygon 0 n = n ^ n := rfl

theorem polygon_succ (k n : ℕ) : polygon (k + 1) n = (polygon k)^[n] n := rfl

/-- 2 inside a polygon is 2 inside two nested polygons with one side less. -/
theorem polygon_succ_two (k : ℕ) : polygon (k + 1) 2 = polygon k (polygon k 2) := rfl

/-- A polygon never makes a number smaller. -/
theorem le_polygon : ∀ k n, n ≤ polygon k n
  | 0, n => by
    rw [polygon_zero]
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact Nat.zero_le _
    · exact Nat.le_self_pow h.ne' n
  | k + 1, n => by
    rw [polygon_succ]
    exact Function.id_le_iterate_of_id_le (le_polygon k) n n

/-- Monotone in the number inside. -/
theorem polygon_mono : ∀ k, Monotone (polygon k)
  | 0 => fun a b h => by
    simp only [polygon_zero]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · exact le_rfl
      · simpa using Nat.one_le_pow b b hb
    · exact (Nat.pow_le_pow_left h a).trans (Nat.pow_le_pow_right (ha.trans_le h) h)
  | k + 1 => fun a b h => by
    simp only [polygon_succ]
    exact ((polygon_mono k).iterate a h).trans
      (Function.monotone_iterate_of_id_le (le_polygon k) h b)

theorem iterate_polygon_lt (k : ℕ) (hk : ∀ a b, 1 ≤ a → a < b → polygon k a < polygon k b) :
    ∀ m a b, 1 ≤ a → a < b → (polygon k)^[m] a < (polygon k)^[m] b
  | 0, _, _, _, h => h
  | m + 1, a, b, ha, h => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact iterate_polygon_lt k hk m _ _ (ha.trans (le_polygon k a)) (hk a b ha h)

/-- Strictly increasing in the number inside, from 1 on. (`0 ^ 0 = 1 ^ 1`, so not from 0.) -/
theorem polygon_lt : ∀ k a b, 1 ≤ a → a < b → polygon k a < polygon k b
  | 0, a, b, ha, h => by
    rw [polygon_zero, polygon_zero]
    exact (Nat.pow_lt_pow_left h (Nat.pos_iff_ne_zero.mp ha)).trans_le
      (Nat.pow_le_pow_right (ha.trans h.le) h.le)
  | k + 1, a, b, ha, h => by
    rw [polygon_succ, polygon_succ]
    exact (iterate_polygon_lt k (polygon_lt k) a a b ha h).trans_le
      (Function.monotone_iterate_of_id_le (le_polygon k) h.le b)

/-- One more side never makes the result smaller. -/
theorem polygon_le_succ (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : polygon k n ≤ polygon (k + 1) n := by
  rw [polygon_succ]
  have h := Function.monotone_iterate_of_id_le (le_polygon k) hn n
  simpa using h

theorem polygon_level_mono {k k' n : ℕ} (h : k ≤ k') (hn : 1 ≤ n) :
    polygon k n ≤ polygon k' n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (polygon_le_succ _ hn)

/-- 2 inside a square is 256. -/
theorem polygon_one_two : polygon 1 2 = 256 := by
  rw [show polygon 1 2 = polygon 0 (polygon 0 2) from polygon_succ_two 0, polygon_zero, polygon_zero]
  norm_num

/-- 2 inside a pentagon is 256 inside a square: 256 inside 256 nested triangles. -/
theorem polygon_two_two : polygon 2 2 = (polygon 0)^[256] 256 := by
  rw [show polygon 2 2 = polygon 1 (polygon 1 2) from polygon_succ_two 1, polygon_one_two]
  exact polygon_succ 0 256

theorem le_polygon_two_two : 256 ≤ polygon 2 2 :=
  calc 256 = polygon 1 2 := polygon_one_two.symm
    _ ≤ polygon 1 (polygon 1 2) := le_polygon 1 _
    _ = polygon 2 2 := (polygon_succ_two 1).symm

/-! ## Polygons and towers of threes -/

/-- `n ^ 2 ≤ 3 ^ n`. -/
theorem sq_le_three_pow : ∀ n : ℕ, n * n ≤ 3 ^ n
  | 0 => by simp
  | 1 => by norm_num
  | 2 => by norm_num
  | n + 3 => by
    have ih := sq_le_three_pow (n + 2)
    rw [pow_succ]
    nlinarith [ih, Nat.zero_le (n * n)]

/-- Each triangle adds a level to a tower of threes below the number: if `3↑↑j ≤ n`, then
`3↑↑(j + m)` is at most `n` inside `m` nested triangles. -/
theorem arrow3_two_add_le_iterate : ∀ m j n, arrow3 2 j ≤ n → 3 ≤ n →
    arrow3 2 (j + m) ≤ (polygon 0)^[m] n
  | 0, _, _, h, _ => h
  | m + 1, j, n, h, h3 => by
    rw [Function.iterate_succ_apply, show j + (m + 1) = j + 1 + m by omega]
    refine arrow3_two_add_le_iterate m (j + 1) _ ?_ (h3.trans (le_polygon 0 n))
    rw [arrow3_two_succ, polygon_zero]
    exact (Nat.pow_le_pow_right (by decide) h).trans (Nat.pow_le_pow_left h3 n)

/-- Each triangle adds only one level to a tower of threes above the square of the number: if
`n ^ 2 ≤ 3↑↑j`, then the square of `n` inside `m` nested triangles is at most `3↑↑(j + m)`. -/
theorem iterate_sq_le : ∀ m j n, n * n ≤ arrow3 2 j →
    (polygon 0)^[m] n * (polygon 0)^[m] n ≤ arrow3 2 (j + m)
  | 0, _, _, h => h
  | m + 1, j, n, h => by
    rw [Function.iterate_succ_apply, show j + (m + 1) = j + 1 + m by omega]
    refine iterate_sq_le m (j + 1) _ ?_
    rw [arrow3_two_succ, polygon_zero]
    calc n ^ n * n ^ n = (n * n) ^ n := (mul_pow n n n).symm
      _ ≤ (3 ^ n) ^ n := Nat.pow_le_pow_left (sq_le_three_pow n) n
      _ = 3 ^ (n * n) := (pow_mul 3 n n).symm
      _ ≤ 3 ^ arrow3 2 j := Nat.pow_le_pow_right (by decide) h

theorem lt_of_mul_self_le {x t : ℕ} (hx : 2 ≤ x) (h : x * x ≤ t) : x < t := by nlinarith

theorem arrow3_two_two : arrow3 2 2 = 27 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, arrow3_two_succ, arrow3_one_arg]
  norm_num

/-- 2 inside a pentagon is at least `3↑↑258`. -/
theorem arrow3_two_le_polygon_two_two : arrow3 2 258 ≤ polygon 2 2 := by
  rw [polygon_two_two]
  exact arrow3_two_add_le_iterate 256 2 256 (by rw [arrow3_two_two]; norm_num) (by norm_num)

/-- 2 inside a pentagon is below `3↑↑259`. -/
theorem polygon_two_two_lt_arrow3_two : polygon 2 2 < arrow3 2 259 := by
  refine lt_of_mul_self_le ((by norm_num : 2 ≤ 256).trans le_polygon_two_two) ?_
  rw [polygon_two_two]
  exact iterate_sq_le 256 3 256 (by rw [arrow3_two_three]; norm_num)

/-- `n` inside a square is at least `3↑↑(n + 1)`, for `n ≥ 3`. -/
theorem arrow3_two_succ_le_polygon_one {n : ℕ} (hn : 3 ≤ n) : arrow3 2 (n + 1) ≤ polygon 1 n := by
  rw [polygon_succ, Nat.add_comm n 1]
  exact arrow3_two_add_le_iterate n 1 n (by rw [arrow3_one_arg]; exact hn) hn

/-- The square of `n` inside a square is at most `3↑↑(2n + 1)`. -/
theorem polygon_one_sq_le (n : ℕ) : polygon 1 n * polygon 1 n ≤ arrow3 2 (n + 1 + n) := by
  rw [polygon_succ]
  refine iterate_sq_le n (n + 1) n ?_
  rw [arrow3_two_succ]
  exact (sq_le_three_pow n).trans
    (Nat.pow_le_pow_right (by decide) ((Nat.le_succ n).trans (succ_le_arrow3_succ 1 n)))

/-- Each square adds a level to a pentation below the number: if `3↑↑↑j ≤ n`, then `3↑↑↑(j + m)`
is at most `n` inside `m` nested squares. -/
theorem arrow3_three_add_le_iterate : ∀ m j n, arrow3 3 j ≤ n → 3 ≤ n →
    arrow3 3 (j + m) ≤ (polygon 1)^[m] n
  | 0, _, _, h, _ => h
  | m + 1, j, n, h, h3 => by
    rw [Function.iterate_succ_apply, show j + (m + 1) = j + 1 + m by omega]
    refine arrow3_three_add_le_iterate m (j + 1) _ ?_ (h3.trans (le_polygon 1 n))
    rw [arrow3_succ_succ]
    exact (arrow3_mono 2 (h.trans (Nat.le_succ n))).trans (arrow3_two_succ_le_polygon_one h3)

/-- Each square adds only one level to a pentation above the number: if `2n + 2 ≤ 3↑↑↑j`, then
twice `n` inside `m` nested squares, plus two, is at most `3↑↑↑(j + m)`. -/
theorem two_mul_iterate_add_two_le : ∀ m j n, 3 ≤ n → 2 * n + 2 ≤ arrow3 3 j →
    2 * (polygon 1)^[m] n + 2 ≤ arrow3 3 (j + m)
  | 0, _, _, _, h => h
  | m + 1, j, n, h3, h => by
    rw [Function.iterate_succ_apply, show j + (m + 1) = j + 1 + m by omega]
    have hg : 3 ≤ polygon 1 n := h3.trans (le_polygon 1 n)
    refine two_mul_iterate_add_two_le m (j + 1) _ hg ?_
    rw [arrow3_succ_succ]
    have hsq := polygon_one_sq_le n
    have hle : arrow3 2 (n + 1 + n) ≤ arrow3 2 (arrow3 3 j) := arrow3_mono 2 (by omega)
    nlinarith

/-- 10 inside a pentagon is at least `3↑↑↑11`. -/
theorem arrow3_three_le_polygon_two_ten : arrow3 3 11 ≤ polygon 2 10 := by
  rw [polygon_succ]
  exact arrow3_three_add_le_iterate 10 1 10 (by rw [arrow3_one_arg]; norm_num) (by norm_num)

/-- 10 inside a pentagon is below `3↑↑↑12`. -/
theorem polygon_two_ten_lt_arrow3_three : polygon 2 10 < arrow3 3 12 := by
  have h2 : 2 * 10 + 2 ≤ arrow3 3 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, arrow3_succ_succ, arrow3_one_arg, arrow3_two_three]
    norm_num
  have h : 2 * (polygon 1)^[10] 10 + 2 ≤ arrow3 3 12 :=
    two_mul_iterate_add_two_le 10 2 10 (by norm_num) h2
  rw [polygon_succ]
  omega

end Googology
