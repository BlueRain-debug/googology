import Googology.Catalog.Arrow

/-!
# Graham's number
-/

namespace Googology

/-- The sequence behind Graham's number: `g₀ = 4` and `g_{k+1} = 3 ↑^{g_k} 3`, two threes with
`g_k` arrows between them. So `g₁ = 3↑↑↑↑3`. -/
@[googol_node "g_{}"]
noncomputable def grahamG : Fn := fun n => ((grahamSeq n : ℕ) : ℕ∞)

/-- Graham's number `g₆₄`. Martin Gardner described it in *Scientific American* in 1977 as an upper
bound, due to Ronald Graham, for a problem in Ramsey theory, and it was long cited as the largest
number ever used in a mathematical proof. -/
@[googol_node "Graham's number"]
noncomputable def graham : Num := ((grahamSeq 64 : ℕ) : ℕ∞)

/-- Every term of Graham's sequence is a finite natural number. -/
@[googol_edge]
theorem grahamG_allFinite : Fn.AllFinite grahamG := fun n => ENat.natCast_ne_top (grahamSeq n)

/-- Graham's number is finite since it is the 64th term of Graham's sequence. -/
@[googol_edge]
theorem graham_ne_top : graham ≠ ⊤ := grahamG_allFinite 64

@[googol_edge]
theorem graham_eq_grahamG : graham = grahamG 64 := rfl

@[googol_edge]
theorem grahamG_strictMono : StrictMono grahamG :=
  fun _ _ h => Nat.cast_lt.mpr (grahamSeq_strictMono h)

@[googol_edge]
theorem grahamG_zero : grahamG 0 = 4 := by
  show ((grahamSeq 0 : ℕ) : ℕ∞) = 4
  exact_mod_cast grahamSeq_zero

/-- Tritri `3↑↑↑3` is smaller than `g₁ = 3↑↑↑↑3`. -/
@[googol_edge]
theorem tritri_lt_grahamG_one : tritri < grahamG 1 := by
  apply Nat.cast_lt.mpr
  rw [grahamSeq_one, show arrow3 4 3 = arrow3 3 (arrow3 3 3) from arrow3_succ_three 3]
  exact Nat.lt_of_succ_le (succ_le_arrow3_succ 2 _)

/-- The first Graham term is pentation at tritri, which is already greater than twelve. -/
@[googol_edge]
theorem pent3_twelve_lt_grahamG_one : pent3 12 < grahamG 1 := by
  apply Nat.cast_lt.mpr
  rw [grahamSeq_one, show arrow3 4 3 = arrow3 3 (arrow3 3 3) from arrow3_succ_three 3]
  apply arrow3_strictMono 2
  calc
    12 < arrow3 2 3 := by rw [arrow3_two_three]; decide
    _ ≤ arrow3 3 3 := arrow3_level_mono (by decide) (by decide)

end Googology
