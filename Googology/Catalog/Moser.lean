import Googology.Graph.Attr
import Googology.Notation.Polygon

/-!
# モーザー数
-/

namespace Googology

/-- メガ(五角形の中の 2)を辺の数とする多角形の中の 2。 -/
@[googol_node "モーザー数"]
noncomputable def moser : Num := ((polygon (polygon 2 2 - 3) 2 : ℕ) : ℕ∞)

end Googology
