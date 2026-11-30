import Googology.Catalog.Arrow

/-!
# グラハム数
-/

namespace Googology

/-- グラハム数列。`g₀ = 4`、`g_{k+1} = 3 ↑^{g_k} 3`。 -/
@[googol_node "g_{}"]
noncomputable def grahamG : Fn := fun n => ((grahamSeq n : ℕ) : ℕ∞)

/-- グラハム数 `g₆₄`。 -/
@[googol_node "グラハム数"]
noncomputable def graham : Num := ((grahamSeq 64 : ℕ) : ℕ∞)

@[googol_edge]
theorem graham_eq_grahamG : graham = grahamG 64 := rfl

@[googol_edge]
theorem grahamG_strictMono : StrictMono grahamG :=
  fun _ _ h => Nat.cast_lt.mpr (grahamSeq_strictMono h)

@[googol_edge]
theorem grahamG_zero : grahamG 0 = 4 := by
  show ((grahamSeq 0 : ℕ) : ℕ∞) = 4
  exact_mod_cast grahamSeq_zero

/-- トリトリ `3↑↑↑3` は `g₁ = 3↑↑↑↑3` より小さい。 -/
@[googol_edge]
theorem tritri_lt_grahamG_one : tritri < grahamG 1 := by
  apply Nat.cast_lt.mpr
  rw [grahamSeq_one, show arrow3 4 3 = arrow3 3 (arrow3 3 3) from arrow3_succ_three 3]
  exact Nat.lt_of_succ_le (succ_le_arrow3_succ 2 _)

end Googology
