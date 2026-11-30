import Googology.Catalog.Arrow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Skewes’s prime-counting bounds

Two papers give explicit bounds for a sign change of the difference between the prime count and the logarithmic integral.
-/

namespace Googology

/-- On p. 278 of his 1933 paper, Skewes exhibits the integer x₀ = 10^(10^(10^34)).
Assuming the Riemann hypothesis, π(x) exceeds li(x) for some x below this bound. -/
@[googol_node "Skewes’s 1933 bound"]
def skewes : Num := ((10 ^ (10 ^ (10 ^ 34)) : ℕ) : ℕ∞)

/-- The ceiling of X₁ = exp(exp(exp(7.703))) in Part I of Skewes's 1955 paper.
The prime-counting crossover below X₁ follows under his hypothesis (H) on zeros of ζ.
The ceiling gives an integer upper bound for the register. -/
@[googol_node "Skewes’s 1955 conditional bound X₁"]
noncomputable def skewesConditional : Num :=
  (⌈Real.exp (Real.exp (Real.exp (7703 / 1000 : ℝ)))⌉₊ : ℕ)

/-- The ceiling of exp(exp(exp(exp(7.705)))). At the end of Part II, Skewes gives
this upper bound for a sign change without assuming the Riemann hypothesis. -/
@[googol_node "Skewes’s 1955 unconditional bound"]
noncomputable def skewesUnconditional : Num :=
  (⌈Real.exp (Real.exp (Real.exp (Real.exp (7705 / 1000 : ℝ))))⌉₊ : ℕ)

/-- The decimal tower 10^(10^(10^1000)), printed as a further upper bound at the end
of the 1955 paper. Its exponent 1000 is itself written as 10³ there. -/
@[googol_node "Skewes’s 1955 decimal bound"]
def skewesDecimal : Num := ((10 ^ (10 ^ (10 ^ 1000)) : ℕ) : ℕ∞)

private theorem two_powers_lt {a b : ℕ} (h : a < b) :
    ((10 ^ (10 ^ a) : ℕ) : ℕ∞) < ((10 ^ (10 ^ b) : ℕ) : ℕ∞) :=
  Nat.cast_lt.mpr (Nat.pow_lt_pow_right (by decide : 1 < 10)
    (Nat.pow_lt_pow_right (by decide : 1 < 10) h))

private theorem three_powers_lt {a b : ℕ} (h : a < b) :
    ((10 ^ (10 ^ (10 ^ a)) : ℕ) : ℕ∞) < ((10 ^ (10 ^ (10 ^ b)) : ℕ) : ℕ∞) :=
  two_powers_lt (Nat.pow_lt_pow_right (by decide : 1 < 10) h)

@[googol_edge] theorem googolplex_lt_skewes : googolplex < skewes :=
  two_powers_lt (a := 100) (b := 10 ^ 34) (by norm_num)

@[googol_edge] theorem skewes_lt_googolduplex : skewes < googolduplex :=
  three_powers_lt (a := 34) (b := 100) (by decide)

@[googol_edge] theorem googolduplex_lt_skewesDecimal : googolduplex < skewesDecimal :=
  three_powers_lt (a := 100) (b := 1000) (by decide)

@[googol_edge] theorem skewes_finite : skewes ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem skewesConditional_finite : skewesConditional ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem skewesUnconditional_finite : skewesUnconditional ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem skewesDecimal_finite : skewesDecimal ≠ ⊤ := ENat.natCast_ne_top _

@[googol_edge] theorem skewesConditional_le_unconditional : skewesConditional ≤ skewesUnconditional := by
  apply Nat.cast_le.mpr
  apply Nat.ceil_mono
  iterate 3 apply Real.exp_le_exp.mpr
  linarith [Real.add_one_le_exp (7705 / 1000 : ℝ)]

end Googology
