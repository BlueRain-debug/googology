import Googology.Graph.Attr
import Googology.Notation.Arrow

/-!
# Numbers written with arrows

The googol, the googolplex, tetration `3↑↑n`, pentation `3↑↑↑n` and tritri.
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
theorem tritri_eq_pent3_three : tritri = pent3 3 := rfl

/-- `3↑↑↑3 = 3↑↑(3↑↑3)`. -/
@[googol_edge]
theorem tritri_eq_tetr3 : tritri = tetr3 7625597484987 := by
  show ((arrow3 3 3 : ℕ) : ℕ∞) = ((arrow3 2 7625597484987 : ℕ) : ℕ∞)
  rw [show arrow3 3 3 = arrow3 2 (arrow3 2 3) from arrow3_succ_three 2, arrow3_two_three]

end Googology
