import Googology.Graph.Attr
import Googology.Notation.Arrow

/-!
# 矢印表記で書ける数

グーゴル、グーゴルプレックス、テトレーション `3↑↑n`、ペンテーション `3↑↑↑n`、トリトリ。
-/

namespace Googology

/-! ## 頂点 -/

@[googol_node "グーゴル"]
noncomputable def googol : Num := ((10 ^ 100 : ℕ) : ℕ∞)

@[googol_node "グーゴルプレックス"]
noncomputable def googolplex : Num := ((10 ^ 10 ^ 100 : ℕ) : ℕ∞)

@[googol_node "3↑↑{}"]
noncomputable def tetr3 : Fn := fun n => ((arrow3 2 n : ℕ) : ℕ∞)

@[googol_node "3↑↑↑{}"]
noncomputable def pent3 : Fn := fun n => ((arrow3 3 n : ℕ) : ℕ∞)

/-- `3↑↑↑3`。 -/
@[googol_node "トリトリ"]
noncomputable def tritri : Num := ((arrow3 3 3 : ℕ) : ℕ∞)

/-! ## 辺 -/

@[googol_edge]
theorem tetr3_strictMono : StrictMono tetr3 :=
  fun _ _ h => Nat.cast_lt.mpr (arrow3_strictMono 1 h)

@[googol_edge]
theorem pent3_strictMono : StrictMono pent3 :=
  fun _ _ h => Nat.cast_lt.mpr (arrow3_strictMono 2 h)

/-- 引数が 1 以上なら、矢印を 1 本増やすと小さくはならない。 -/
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

/-- グーゴルプレックスは `3↑↑5` より小さい。 -/
@[googol_edge]
theorem googolplex_lt_tetr3_five : googolplex < tetr3 5 :=
  Nat.cast_lt.mpr (ten_pow_lt_arrow3_two_five (by positivity) three_mul_googol_le)

@[googol_edge]
theorem tritri_eq_pent3_three : tritri = pent3 3 := rfl

/-- `3↑↑↑3 = 3↑↑(3↑↑3)`。 -/
@[googol_edge]
theorem tritri_eq_tetr3 : tritri = tetr3 7625597484987 := by
  show ((arrow3 3 3 : ℕ) : ℕ∞) = ((arrow3 2 7625597484987 : ℕ) : ℕ∞)
  rw [show arrow3 3 3 = arrow3 2 (arrow3 2 3) from arrow3_succ_three 2, arrow3_two_three]

end Googology
