import Googology.Graph.Attr
import Googology.Notation.PolygonBounds
import Googology.Catalog.Arrow

/-!
# The mega, the megiston and Moser's number

Three numbers written with polygons. The mega and the megiston are Hugo Steinhaus's; Moser's number
uses Leo Moser's extension of the notation to polygons with any number of sides.
-/

namespace Googology

/-- The mega, in Steinhaus–Moser notation: 2 inside a pentagon, which Steinhaus drew as a circle.
It equals 256 inside a square, that is 256 inside 256 nested triangles. Source: Wikipedia,
“Steinhaus–Moser notation”, which cites Hugo Steinhaus, *Mathematical Snapshots* (Oxford
University Press, 1969), pp. 28–29. -/
@[googol_node "Mega"]
noncomputable def mega : Num := ((polygon 2 2 : ℕ) : ℕ∞)

/-- The megiston, in Steinhaus–Moser notation: 10 inside a pentagon, which Steinhaus drew as a
circle. Source: Wikipedia, “Steinhaus–Moser notation”, which cites Hugo Steinhaus, *Mathematical
Snapshots* (Oxford University Press, 1969), pp. 28–29. -/
@[googol_node "Megiston"]
noncomputable def megiston : Num := ((polygon 2 10 : ℕ) : ℕ∞)

/-- Moser's number, in Steinhaus–Moser notation: 2 inside a polygon whose number of sides is the
*mega*, where the mega is 2 inside a pentagon. The notation extends Hugo Steinhaus's triangle,
square and circle to polygons with any number of sides and is due to Leo Moser. -/
@[googol_node "Moser's number"]
noncomputable def moser : Num := ((polygon (polygon 2 2 - 3) 2 : ℕ) : ℕ∞)

/-- The mega is at least `3↑↑258`: each of the 256 triangles around 256 adds a level to a tower of
threes, and 256 is above `3↑↑2 = 27`. -/
@[googol_edge]
theorem tetr3_le_mega : tetr3 258 ≤ mega :=
  Nat.cast_le.mpr arrow3_two_le_polygon_two_two

private theorem lt_of_odd_even_bound {a b : ℕ} (bound : a ≤ b) (ha : Odd a) (hb : Even b) :
    a < b := by
  apply lt_of_le_of_ne bound
  rintro rfl
  exact (Nat.not_even_iff_odd.mpr ha) hb

/-- The tower of 258 threes is odd and the mega is even, so its lower bound is strict. -/
@[googol_edge]
theorem tetr3_lt_mega : tetr3 258 < mega :=
  Nat.cast_lt.mpr (lt_of_odd_even_bound arrow3_two_le_polygon_two_two
    (arrow3_succ_odd 1 258) (polygon_pos_even 2 2 ⟨by decide, by decide⟩).2)

/-- The mega is below `3↑↑259`: each triangle adds only one level, and the square of 256 is below
`3↑↑3`. Together with `tetr3_le_mega` this places the mega between two neighbouring towers. -/
@[googol_edge]
theorem mega_lt_tetr3 : mega < tetr3 259 :=
  Nat.cast_lt.mpr polygon_two_two_lt_arrow3_two

@[googol_edge]
theorem mega_lt_megiston : mega < megiston :=
  Nat.cast_lt.mpr (polygon_lt 2 2 10 (by norm_num) (by norm_num))

/-- The megiston is at least `3↑↑↑11`: each of the ten squares around 10 adds a level of
pentation. -/
@[googol_edge]
theorem pent3_le_megiston : pent3 11 ≤ megiston :=
  Nat.cast_le.mpr arrow3_three_le_polygon_two_ten

/-- The lower bound `3↑↑↑11` is odd and the megiston is even, so they cannot be equal. -/
@[googol_edge]
theorem pent3_lt_megiston : pent3 11 < megiston :=
  Nat.cast_lt.mpr (lt_of_odd_even_bound arrow3_three_le_polygon_two_ten
    (arrow3_succ_odd 2 11) (polygon_pos_even 2 10 ⟨by decide, by decide⟩).2)

/-- The megiston is below `3↑↑↑12`. Together with `pent3_le_megiston` this places the megiston
between two neighbouring levels of pentation. -/
@[googol_edge]
theorem megiston_lt_pent3 : megiston < pent3 12 :=
  Nat.cast_lt.mpr polygon_two_ten_lt_arrow3_three

/-- The megiston is smaller than Moser's number: 10 is less than the mega, so 10 inside a pentagon
is less than the mega inside a pentagon, which is 2 inside a hexagon; and Moser's polygon has far
more than six sides. -/
@[googol_edge]
theorem megiston_lt_moser : megiston < moser := by
  have h256 := le_polygon_two_two
  have h : polygon 2 10 < polygon (polygon 2 2 - 3) 2 :=
    calc polygon 2 10 < polygon 2 (polygon 2 2) := polygon_lt 2 10 _ (by norm_num) (by omega)
      _ = polygon 3 2 := (polygon_succ_two 2).symm
      _ ≤ polygon (polygon 2 2 - 3) 2 := polygon_level_mono (by omega) (by norm_num)
  exact Nat.cast_lt.mpr h

end Googology
