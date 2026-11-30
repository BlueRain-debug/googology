import Googology.Graph.Attr
import Googology.Notation.ArrowTen
import Googology.Catalog.Arrow
import Googology.Catalog.Graham

/-!
# Three of Jonathan Bowers's numbers

The decker, the giggol and the tridecal: the entries `{10, 10, 2}`, `{10, 100, 2}` and
`{10, 10, 10}` of Bowers's array notation, written here with arrows.
-/

namespace Googology

/-- The decker: `10↑↑10`, a power tower of ten tens. It is `{10, 10, 2}` in Bowers's array
notation, and the name is Jonathan Bowers's. Source: Googology Wiki, “Decker”, which cites Bowers's
page “Infinity Scrapers”. -/
@[googol_node "Decker"]
noncomputable def decker : Num := ((arrow 10 2 10 : ℕ) : ℕ∞)

/-- The giggol: `10↑↑100`, a power tower of a hundred tens. It is `{10, 100, 2}` in Bowers's array
notation, and the name is Jonathan Bowers's. Source: Googology Wiki, “Giggol”, which cites Bowers's
page “Infinity Scrapers”. -/
@[googol_node "Giggol"]
noncomputable def giggol : Num := ((arrow 10 2 100 : ℕ) : ℕ∞)

/-- The tridecal: `{10, 10, 10}` in Bowers's array notation, that is 10 and 10 with ten up-arrows
between them. The name is Jonathan Bowers's. Source: Googology Wiki, “Tridecal”, which cites
Bowers's page “Infinity Scrapers”. -/
@[googol_node "Tridecal"]
noncomputable def tridecal : Num := ((arrow 10 10 10 : ℕ) : ℕ∞)

/-- A tower of ten threes is smaller than a tower of ten tens. -/
@[googol_edge]
theorem tetr3_lt_decker : tetr3 10 < decker :=
  Nat.cast_lt.mpr (arrow3_two_lt_arrow_ten 9)

/-- The decker is below `3↑↑11`: the larger base is worth less than one more level. -/
@[googol_edge]
theorem decker_lt_tetr3 : decker < tetr3 11 :=
  Nat.cast_lt.mpr (arrow_ten_lt_arrow3_succ 0 10)

@[googol_edge]
theorem tetr3_lt_giggol : tetr3 100 < giggol :=
  Nat.cast_lt.mpr (arrow3_two_lt_arrow_ten 99)

/-- The giggol is below `3↑↑101`. -/
@[googol_edge]
theorem giggol_lt_tetr3 : giggol < tetr3 101 :=
  Nat.cast_lt.mpr (arrow_ten_lt_arrow3_succ 0 100)

/-- `g₁ = 3↑↑↑↑3` is smaller than the tridecal, which has ten arrows where `g₁` has four. -/
@[googol_edge]
theorem grahamG_one_lt_tridecal : grahamG 1 < tridecal := by
  have h : grahamSeq 1 < arrow 10 10 10 :=
    calc grahamSeq 1 = arrow3 4 3 := grahamSeq_one
      _ ≤ arrow3 10 3 := arrow3_level_mono (by norm_num) (by norm_num)
      _ < arrow3 10 10 := arrow3_strictMono 9 (by norm_num)
      _ ≤ arrow 10 10 10 := arrow3_le_arrow_ten 10 10
  exact Nat.cast_lt.mpr h

/-- The tridecal is smaller than `g₂`: it is below `3 ↑¹⁰ 11`, hence below `3 ↑¹¹ 3`, and `g₂` is
two threes with `g₁` arrows between them. -/
@[googol_edge]
theorem tridecal_lt_grahamG_two : tridecal < grahamG 2 := by
  have h11 : 11 ≤ arrow3 10 3 := (by norm_num : 11 ≤ 10 + 9).trans (add_nine_le_arrow3_three 10)
  have hg : 11 ≤ grahamSeq 1 := by
    rw [grahamSeq_one]
    exact (by norm_num : 11 ≤ 4 + 9).trans (add_nine_le_arrow3_three 4)
  have h : arrow 10 10 10 < grahamSeq 2 :=
    calc arrow 10 10 10 < arrow3 10 11 := arrow_ten_lt_arrow3_succ 8 10
      _ ≤ arrow3 10 (arrow3 10 3) := arrow3_mono 10 h11
      _ = arrow3 11 3 := (arrow3_succ_three 10).symm
      _ ≤ arrow3 (grahamSeq 1) 3 := arrow3_level_mono hg (by norm_num)
      _ = grahamSeq 2 := (grahamSeq_succ 1).symm
  exact Nat.cast_lt.mpr h

end Googology
