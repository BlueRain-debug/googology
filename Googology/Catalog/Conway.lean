import Googology.Catalog.Graham
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Iterate

/-!
# Conway's four-term chains

Holding the first two entries fixed turns Conway and Guy's chained-arrow rule into ordinary
iteration. Two chains give bounds for Graham's number, and four threes pass the upper bound.
The rules are in *The Book of Numbers* (1996), pp. 60–62.
-/

namespace Googology

/-- Row d evaluates a → b → c → (d + 1) at c ≥ 1. The first value of every row is a^b.
Increasing c by one in a higher row applies the preceding row to the previous answer. -/
def conwayRow (a b : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun c => arrow a c b
  | d + 1 => fun c => (conwayRow a b d)^[c - 1] (a ^ b)

/-- The lower of the two consecutive four-term Conway chains bracketing Graham's number.
The third entry counts the number of iterations of n ↦ 3 ↑ⁿ 3 starting at 1.
Conway and Guy, *The Book of Numbers*, and Robert Munafo, *Large Numbers*, notes on Graham's number. -/
@[googol_node "3→3→64→2"]
noncomputable def chainLower : Num := (conwayRow 3 3 1 64 : ℕ)

/-- The upper four-term Conway chain bracketing Graham's number. One more application of
n ↦ 3 ↑ⁿ 3 to the lower chain gives this value. Robert Munafo, *Large Numbers*, notes on Graham's number. -/
@[googol_node "3→3→65→2"]
noncomputable def chainUpper : Num := (conwayRow 3 3 1 65 : ℕ)

/-- Conway's chain of four threes, also called Conway's tetratri. The final 3 adds a new level
of iteration. Bowers's tetratri uses braces and a different recurrence.
John Conway and Richard Guy, *The Book of Numbers*, pp. 60–62. -/
@[googol_node "3→3→3→3"]
noncomputable def chain3333 : Num := (conwayRow 3 3 2 3 : ℕ)

private def nextArrow (n : ℕ) := arrow3 n 3

private theorem nextArrow_strict : StrictMono nextArrow := by
  apply strictMono_nat_of_lt_succ
  intro n
  change arrow3 n 3 < arrow3 (n + 1) 3
  rw [arrow3_succ_three]
  have := three_mul_le_arrow3 n (arrow3 n 3)
  have := add_nine_le_arrow3_three n
  omega

private theorem graham_iter (n : ℕ) : grahamSeq n = nextArrow^[n] 4 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [grahamSeq_succ, Function.iterate_succ_apply', ← ih]; rfl

private theorem conway_two (n : ℕ) : conwayRow 3 3 1 (n + 1) = nextArrow^[n] 27 := by
  simp only [conwayRow, Nat.add_one_sub_one]
  rfl

@[googol_edge] theorem chainLower_lt_graham : chainLower < graham := by
  apply Nat.cast_lt.mpr
  rw [conway_two 63, graham_iter, Function.iterate_succ_apply]
  apply nextArrow_strict.iterate 63
  change 27 < arrow3 4 3
  rw [arrow3_succ_three 3]
  have h : 27 ≤ arrow3 3 3 := by
    calc 27 = arrow3 1 3 := by rw [arrow3_one]; decide
         _ ≤ _ := arrow3_level_mono (by decide) (by decide)
  have := three_mul_le_arrow3 3 (arrow3 3 3)
  omega

@[googol_edge] theorem graham_lt_chainUpper : graham < chainUpper := by
  apply Nat.cast_lt.mpr
  rw [conway_two 64, graham_iter]
  exact nextArrow_strict.iterate 64 (by decide : 4 < 27)

@[googol_edge] theorem chainUpper_lt_four_threes : chainUpper < chain3333 := by
  apply Nat.cast_lt.mpr
  let row := conwayRow 3 3 1
  change row 65 < row (row 27)
  have growing : StrictMono (fun n => nextArrow^[n] 27) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [Function.iterate_succ_apply']
    have := add_nine_le_arrow3_three (nextArrow^[n] 27)
    change _ < arrow3 _ 3
    omega
  have gain (n : ℕ) : 27 + 9 * n ≤ nextArrow^[n] 27 := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have := add_nine_le_arrow3_three (nextArrow^[n] 27)
      change _ ≤ arrow3 _ 3
      omega
  change nextArrow^[64] 27 < nextArrow^[row 27 - 1] 27
  apply growing
  have h : 27 + 9 * 26 ≤ row 27 := gain 26
  omega

/-- Pentation at twelve passes `g₁`, Graham's number and the upper four-term chain. -/
@[googol_edge]
theorem pent3_12_lt_chain3333 : pent3 12 < chain3333 := by
  have hg : grahamG 1 < graham := by
    rw [graham_eq_grahamG]
    exact grahamG_strictMono (by norm_num : 1 < 64)
  exact pent3_twelve_lt_grahamG_one.trans
    (hg.trans (graham_lt_chainUpper.trans chainUpper_lt_four_threes))

@[googol_edge] theorem chainLower_finite : chainLower ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem chainUpper_finite : chainUpper ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem chain3333_finite : chain3333 ≠ ⊤ := ENat.natCast_ne_top _

end Googology
