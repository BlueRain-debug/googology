import Googology.Graph.Attr
import Googology.Notation.Arrow

/-!
# Numbers written with arrows

The googol, the googolplex, the googolduplex, tetration `3↑↑n`, pentation `3↑↑↑n` and tritri.
-/

namespace Googology

/-! ## Nodes -/

/-- `10 ^ 100`: a one followed by a hundred zeros. The name was coined around 1920 by Milton Sirotta,
the nine-year-old nephew of the mathematician Edward Kasner, and reached a wide audience through
Kasner and Newman's *Mathematics and the Imagination* (1940). -/
@[googol_node "Googol"]
noncomputable def googol : Num := ((10 ^ 100 : ℕ) : ℕ∞)

/-- `10 ^ googol`, that is `10 ^ 10 ^ 100`: a one followed by a googol zeros. It was introduced
together with the googol in Kasner and Newman's *Mathematics and the Imagination* (1940). -/
@[googol_node "Googolplex"]
noncomputable def googolplex : Num := ((10 ^ 10 ^ 100 : ℕ) : ℕ∞)

/-- `10 ^ googolplex`, that is `10 ^ 10 ^ 10 ^ 100`: a one followed by a googolplex zeros. It is
also called googolplexplex and googolplexian. Source: Googology Wiki, “Googolduplex”, which cites
Richard Elwes, *Huge Numbers* (Basic Books), p. 141. -/
@[googol_node "Googolduplex"]
noncomputable def googolduplex : Num := ((10 ^ 10 ^ 10 ^ 100 : ℕ) : ℕ∞)

/-- Tetration with base 3 in Knuth's up-arrow notation: `3↑↑n` is a power tower of `n` threes.
`3↑↑1 = 3`, `3↑↑2 = 27`, `3↑↑3 = 7625597484987`. -/
@[googol_node "3↑↑{}"]
noncomputable def tetr3 : Fn := fun n => ((arrow3 2 n : ℕ) : ℕ∞)

/-- Pentation with base 3 in Knuth's up-arrow notation: `3↑↑↑n` is `3↑↑(3↑↑(⋯))` with `n` threes.
Each step replaces the height of a power tower of threes by the previous value. -/
@[googol_node "3↑↑↑{}"]
noncomputable def pent3 : Fn := fun n => ((arrow3 3 n : ℕ) : ℕ∞)

/-- `3↑↑↑3`: a power tower of 7,625,597,484,987 threes. The name is Jonathan Bowers's. It is the
first step towards Graham's number, since `g₁ = 3↑↑↑↑3 = 3↑↑↑(3↑↑↑3)`. -/
@[googol_node "Tritri"]
noncomputable def tritri : Num := ((arrow3 3 3 : ℕ) : ℕ∞)

/-! ## Edges -/

@[googol_edge]
theorem tetr3_strictMono : StrictMono tetr3 :=
  fun _ _ h => Nat.cast_lt.mpr (arrow3_strictMono 1 h)

@[googol_edge]
theorem pent3_strictMono : StrictMono pent3 :=
  fun _ _ h => Nat.cast_lt.mpr (arrow3_strictMono 2 h)

/-- From argument 1 on, one more arrow never gives a smaller number. -/
@[googol_edge]
theorem tetr3_le_pent3 : Fn.LeFrom 1 tetr3 pent3 :=
  fun _ hn => Nat.cast_le.mpr (arrow3_level_mono (by decide) hn)

@[googol_edge]
theorem tetr3_three : tetr3 3 = 7625597484987 := by
  show ((arrow3 2 3 : ℕ) : ℕ∞) = 7625597484987
  exact_mod_cast arrow3_two_three

@[googol_edge]
theorem tetr3_three_lt_googol : (7625597484987 : ℕ∞) < googol := by
  have h : (7625597484987 : ℕ) < 10 ^ 100 := by norm_num
  show (7625597484987 : ℕ∞) < ((10 ^ 100 : ℕ) : ℕ∞)
  exact_mod_cast h

@[googol_edge]
theorem googol_lt_googolplex : googol < googolplex :=
  Nat.cast_lt.mpr (lt_ten_pow_self (10 ^ 100))

/-- The googolplex is smaller than `3↑↑5`, a power tower of five threes. -/
@[googol_edge]
theorem googolplex_lt_tetr3_five : googolplex < tetr3 5 :=
  Nat.cast_lt.mpr (ten_pow_lt_arrow3_two_five (by positivity) three_mul_googol_le)

@[googol_edge]
theorem googolplex_lt_googolduplex : googolplex < googolduplex :=
  Nat.cast_lt.mpr (lt_ten_pow_self (10 ^ 10 ^ 100))

/-! The lemmas below keep every exponent a variable. Applied to a number such as `10 ^ 10 ^ 100`
they give the statement that is wanted without Lean ever looking inside the power. -/

/-- `3 ^ e < 10 ^ N` when `e ≤ N`. -/
theorem three_pow_lt_ten_pow {e N : ℕ} (he : e ≠ 0) (h : e ≤ N) : 3 ^ e < 10 ^ N :=
  (Nat.pow_lt_pow_left (by decide) he).trans_le (Nat.pow_le_pow_right (by decide) h)

/-- `3 * 10 ^ N ≤ 3 ^ e` when `3 * N + 1 ≤ e`, since `10 < 27 = 3 ^ 3`. -/
theorem three_mul_ten_pow_le_pow {N e : ℕ} (he : 3 * N + 1 ≤ e) : 3 * 10 ^ N ≤ 3 ^ e :=
  calc 3 * 10 ^ N ≤ 3 * 27 ^ N := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by decide) N)
    _ = 3 ^ (3 * N + 1) := by
        rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ← pow_mul]
        exact (pow_succ' 3 (3 * N)).symm
    _ ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) he

/-- `10 ^ N < 3 ^ e` when `3 * N ≤ e` and `N ≠ 0`. -/
theorem ten_pow_lt_three_pow {N e : ℕ} (hN : N ≠ 0) (h : 3 * N ≤ e) : 10 ^ N < 3 ^ e :=
  calc 10 ^ N < 27 ^ N := Nat.pow_lt_pow_left (by decide) hN
    _ = 3 ^ (3 * N) := by rw [pow_mul]; norm_num
    _ ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) h

theorem ten_pow_ne_zero (N : ℕ) : 10 ^ N ≠ 0 := by positivity

/-- `3↑↑5`, a power tower of five threes, is smaller than the googolduplex. -/
@[googol_edge]
theorem tetr3_five_lt_googolduplex : tetr3 5 < googolduplex := by
  -- `3↑↑3 ≤ 10 ^ 100`, so `3↑↑4 < 10 ^ 10 ^ 100`, so `3↑↑5 < 10 ^ 10 ^ 10 ^ 100`.
  have h3 : arrow3 2 3 ≤ 10 ^ 100 := by rw [arrow3_two_three]; norm_num
  have h4 : arrow3 2 4 < 10 ^ 10 ^ 100 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, arrow3_two_succ]
    exact three_pow_lt_ten_pow (by rw [arrow3_two_three]; decide) h3
  have hpos : 0 < arrow3 2 4 := lt_of_lt_of_le (by positivity) three_mul_googol_le
  have h5 : arrow3 2 5 < 10 ^ 10 ^ 10 ^ 100 := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, arrow3_two_succ]
    exact three_pow_lt_ten_pow hpos.ne' h4.le
  exact Nat.cast_lt.mpr h5

/-- The googolduplex is smaller than a power tower of six threes. -/
@[googol_edge]
theorem googolduplex_lt_tetr3_six : googolduplex < tetr3 6 := by
  -- `3 * 10 ^ 100 < 3↑↑4`, then `3 * 10 ^ 10 ^ 100 ≤ 3↑↑5`, then `10 ^ 10 ^ 10 ^ 100 < 3↑↑6`.
  have aux : ∀ e, 3 * 100 + 1 < e → 3 * 10 ^ 100 + 1 ≤ 3 ^ e := fun e he =>
    Nat.succ_le_of_lt (lt_of_le_of_lt (three_mul_googol_le_pow le_rfl)
      (Nat.pow_lt_pow_right (by decide) he))
  have h4 : 3 * 10 ^ 100 + 1 ≤ arrow3 2 4 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, arrow3_two_succ]
    apply aux
    rw [arrow3_two_three]
    decide
  have h5 : 3 * 10 ^ 10 ^ 100 ≤ arrow3 2 5 := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, arrow3_two_succ]
    exact three_mul_ten_pow_le_pow h4
  have h6 : 10 ^ 10 ^ 10 ^ 100 < arrow3 2 6 := by
    rw [show (6 : ℕ) = 5 + 1 from rfl, arrow3_two_succ]
    exact ten_pow_lt_three_pow (ten_pow_ne_zero _) h5
  exact Nat.cast_lt.mpr h6

/-- The googolduplex lies below `3↑↑6`, and tritri is a power tower of 7,625,597,484,987 threes. -/
@[googol_edge]
theorem googolduplex_lt_tritri : googolduplex < tritri := by
  apply googolduplex_lt_tetr3_six.trans_le
  apply Nat.cast_le.mpr
  rw [show arrow3 3 3 = arrow3 2 (arrow3 2 3) from arrow3_succ_three 2, arrow3_two_three]
  exact arrow3_mono 2 (by norm_num)

@[googol_edge]
theorem tritri_eq_pent3_three : tritri = pent3 3 := rfl

/-- `3↑↑↑3 = 3↑↑(3↑↑3)`. -/
@[googol_edge]
theorem tritri_eq_tetr3 : tritri = tetr3 7625597484987 := by
  show ((arrow3 3 3 : ℕ) : ℕ∞) = ((arrow3 2 7625597484987 : ℕ) : ℕ∞)
  rw [show arrow3 3 3 = arrow3 2 (arrow3 2 3) from arrow3_succ_three 2, arrow3_two_three]

end Googology
