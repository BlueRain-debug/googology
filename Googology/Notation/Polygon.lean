import Mathlib.Logic.Function.Iterate

/-!
# Polygon notation (Steinhaus–Moser notation)

`n` inside a triangle is `n ^ n`. `n` inside a polygon with `k + 1` sides is `n` inside `n` nested
polygons with `k` sides.
-/

namespace Googology

/-- `polygon k n` is `n` inside a polygon with `k + 3` sides. -/
def polygon : ℕ → ℕ → ℕ
  | 0, n => n ^ n
  | k + 1, n => (polygon k)^[n] n

end Googology
