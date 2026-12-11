import Googology.Catalog.BowersArrays
import Mathlib.Order.Iterate

/-!
# Comparing named arrays

With a fixed base and right argument, increasing the arrow count gives a comparison without
expanding either number. For the corporol the arrow count is itself iterated 99 times.
-/

namespace Googology

private theorem ten_arg_strict (k : ℕ) : StrictMono (arrow 10 k) := by
  apply strictMono_nat_of_lt_succ
  intro b
  cases k with
  | zero => simp [arrow]
  | succ k =>
    rw [arrow_succ_succ]
    have hp := (succ_le_arrow3_succ k b).trans (arrow3_le_arrow_ten (k+1) b)
    have h := (three_mul_le_arrow3 k (arrow 10 (k+1) b)).trans (arrow3_le_arrow_ten k _)
    omega

private theorem ten_rank_strict {b : ℕ} (hb : 3 ≤ b) : StrictMono (fun k => arrow 10 k b) := by
  apply strictMono_nat_of_lt_succ
  intro k
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  rw [arrow_succ_succ]
  apply ten_arg_strict
  have := (three_mul_le_arrow3 (k+1) v).trans (arrow3_le_arrow_ten (k+1) v)
  omega

@[googol_edge] theorem giggol_lt_giggolplex : giggol < giggolplex := by
  apply Nat.cast_lt.mpr
  apply ten_arg_strict
  exact lt_of_lt_of_le (by decide : 100 < 3 * 100)
    ((three_mul_le_arrow3 2 100).trans (arrow3_le_arrow_ten 2 100))

@[googol_edge] theorem giggol_lt_gaggol : giggol < gaggol :=
  Nat.cast_lt.mpr (ten_rank_strict (by decide : 3 ≤ 100) (by decide : 2 < 3))

@[googol_edge] theorem gaggol_lt_geegol : gaggol < geegol :=
  Nat.cast_lt.mpr (ten_rank_strict (by decide : 3 ≤ 100) (by decide : 3 < 4))

@[googol_edge] theorem geegol_lt_gigol : geegol < gigol :=
  Nat.cast_lt.mpr (ten_rank_strict (by decide : 3 ≤ 100) (by decide : 4 < 5))

@[googol_edge] theorem gigol_lt_goggol : gigol < goggol :=
  Nat.cast_lt.mpr (ten_rank_strict (by decide : 3 ≤ 100) (by decide : 5 < 6))

@[googol_edge] theorem goggol_lt_gagol : goggol < gagol :=
  Nat.cast_lt.mpr (ten_rank_strict (by decide : 3 ≤ 100) (by decide : 6 < 7))

@[googol_edge] theorem gagol_lt_tridecal : gagol < tridecal := by
  apply Nat.cast_lt.mpr
  calc arrow 10 7 100 < arrow 10 7 (arrow 10 8 9) := by
         apply ten_arg_strict
         exact (by decide : 100 < 3 ^ 9).trans_le (by
           rw [← arrow3_one]
           exact (arrow3_level_mono (by decide : 1 ≤ 8) (by decide)).trans (arrow3_le_arrow_ten 8 9))
       _ = arrow 10 8 10 := (arrow_succ_succ 10 7 9).symm
       _ < arrow 10 10 10 := ten_rank_strict (by decide : 3 ≤ 10) (by decide : 8 < 10)

@[googol_edge] theorem tridecal_lt_boogol : tridecal < boogol :=
  Nat.cast_lt.mpr (ten_rank_strict (by decide : 3 ≤ 10) (by decide : 10 < 100))

/-- The giggol reaches the boogol through the named three-entry arrays. -/
@[googol_edge]
theorem giggol_lt_boogol : giggol < boogol :=
  giggol_lt_gaggol.trans (gaggol_lt_geegol.trans (geegol_lt_gigol.trans
    (gigol_lt_goggol.trans (goggol_lt_gagol.trans (gagol_lt_tridecal.trans
      tridecal_lt_boogol)))))

private def tenStep (n : ℕ) := arrow 10 n 10

private theorem three_lt_tenStep (k : ℕ) : arrow3 k 3 < tenStep k :=
  (arrow3_le_arrow_ten k 3).trans_lt (ten_arg_strict k (by decide : 3 < 10))

private theorem tenStep_grows (k : ℕ) : k < tenStep k :=
  lt_of_lt_of_le (by omega : k < k + 9) ((add_nine_le_arrow3_three k).trans (three_lt_tenStep k).le)

@[googol_edge] theorem boogol_lt_boogolplex : boogol < boogolplex :=
  Nat.cast_lt.mpr (ten_rank_strict (by decide : 3 ≤ 10) (tenStep_grows 100))

/-- Even 64 iterations at base ten pass Graham's 64 iterations at base three. -/
@[googol_edge] theorem graham_lt_corporol : graham < corporol := by
  apply Nat.cast_lt.mpr
  rw [LinearArray.one_two 10 100 (by decide)]
  have iter (n : ℕ) : grahamSeq n < tenStep^[n] 10 := by
    induction n with
    | zero => exact (by decide : 4 < 10)
    | succ n ih =>
      rw [grahamSeq_succ, Function.iterate_succ_apply']
      exact (three_lt_tenStep _).trans (ten_rank_strict (by decide : 3 ≤ 10) ih)
  exact (iter 64).trans_le
    (Function.monotone_iterate_of_id_le (fun n => (tenStep_grows n).le) (by decide : 64 ≤ 99) 10)

/-- Two substitutions of the boogol arrow count fit inside the corporol's 99 iterations. -/
@[googol_edge] theorem boogolplex_lt_corporol : boogolplex < corporol := by
  apply Nat.cast_lt.mpr
  rw [LinearArray.one_two 10 100 (by decide)]
  have h : 100 < tenStep 10 := calc
    100 < 3 ^ 10 := by decide
    _ = arrow3 1 10 := (arrow3_one 10).symm
    _ ≤ arrow3 10 10 := arrow3_level_mono (by decide) (by decide)
    _ ≤ tenStep 10 := arrow3_le_arrow_ten 10 10
  have mono : StrictMono tenStep := ten_rank_strict (by decide : 3 ≤ 10)
  exact (mono (mono h)).trans_le
    (Function.monotone_iterate_of_id_le (fun n => (tenStep_grows n).le)
      (by decide : 3 ≤ 99) 10)

-- At fourth entry two, every row is an iteration starting at ten.
private noncomputable def rankRow (c b : ℕ) := LinearArray.value 10 b [c + 1, 2]

private theorem rankRow_succ (c b : ℕ) :
    rankRow (c + 1) b = (rankRow c)^[b - 1] 10 := LinearArray.four_succ 10 b c

private theorem iter_gain {f : ℕ → ℕ} (h : ∀ x, 10 ≤ x → x + 9 ≤ f x) (m : ℕ) :
    10 + 9 * m ≤ f^[m] 10 := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have step := h (f^[m] 10) (by omega)
    omega

private theorem rankRow_bound (c b : ℕ) (hb : 0 < b) : 9 * b + 1 ≤ rankRow c b := by
  induction c generalizing b with
  | zero =>
    rw [rankRow, LinearArray.one_two 10 b (by decide)]
    have h := iter_gain (f := tenStep) (fun x _ =>
      (add_nine_le_arrow3_three x).trans (three_lt_tenStep x).le) (b - 1)
    change _ ≤ tenStep^[b - 1] 10
    omega
  | succ c ih =>
    rw [rankRow_succ]
    have step (x : ℕ) (hx : 10 ≤ x) : x + 9 ≤ rankRow c x := by have := ih x (by omega); omega
    have := iter_gain step (b - 1)
    omega

private theorem rankRow_strict (c : ℕ) : StrictMono (fun n => rankRow c (n + 1)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases c with
  | zero =>
    simp only [rankRow, LinearArray.one_two 10 _ (by decide), Nat.add_one_sub_one]
    rw [Function.iterate_succ_apply']
    exact tenStep_grows _
  | succ c =>
    simp only [rankRow_succ, Nat.add_one_sub_one]
    rw [Function.iterate_succ_apply']
    have step (x : ℕ) (hx : 10 ≤ x) : x + 9 ≤ rankRow c x := by
      have := rankRow_bound c x (by omega); omega
    have := iter_gain step n
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 9)) (step _ (by omega))

private theorem rankRow_lt (c : ℕ) {b d : ℕ} (hb : 0 < b) (h : b < d) :
    rankRow c b < rankRow c d := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact rankRow_strict c (by omega : b < d)

/-- Increasing the third entry from one to a hundred more than compensates for changing
the prime from a hundred to ten. -/
@[googol_edge] theorem corporol_lt_biggol : corporol < biggol := by
  apply Nat.cast_lt.mpr
  change rankRow 0 100 < rankRow 99 10
  have step (c x : ℕ) (hx : 10 ≤ x) : x + 9 ≤ rankRow c x := by
    have := rankRow_bound c x (by omega); omega
  have mono : Monotone (fun c => rankRow c 10) := by
    apply monotone_nat_of_le_succ
    intro c
    rw [rankRow_succ, show 10 - 1 = 8 + 1 from rfl, Function.iterate_succ_apply']
    have := iter_gain (step c) 8
    exact (rankRow_lt c (by decide) (by omega : 10 < (rankRow c)^[8] 10)).le
  apply lt_of_lt_of_le _ (mono (by decide : 1 ≤ 99))
  change rankRow 0 100 < rankRow (0 + 1) 10
  rw [rankRow_succ, show 10 - 1 = 8 + 1 from rfl, Function.iterate_succ_apply']
  apply rankRow_lt 0 (by decide)
  rw [show 8 = 7 + 1 from rfl, Function.iterate_succ_apply']
  have lower := iter_gain (step 0) 7
  have grow := rankRow_bound 0 ((rankRow 0)^[7] 10) (by omega)
  omega

end Googology
