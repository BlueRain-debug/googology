import Googology.Graph.Attr
import Googology.Notation.Polygon

/-!
# Moser's number
-/

namespace Googology

/-- Moser's number, in Steinhaus–Moser notation: 2 inside a polygon whose number of sides is the
*mega*, where the mega is 2 inside a pentagon. The notation extends Hugo Steinhaus's triangle,
square and circle to polygons with any number of sides and is due to Leo Moser. -/
@[googol_node "Moser's number"]
noncomputable def moser : Num := ((polygon (polygon 2 2 - 3) 2 : ℕ) : ℕ∞)

end Googology
