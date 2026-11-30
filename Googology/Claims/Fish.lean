import Googology.Catalog.Fish
import Googology.Catalog.Graham

/-! # Fish's comparisons of the first three versions -/

namespace Googology

/-- Fish's first construction passes Graham's number. -/
@[googol_edge "Fish, Googology in Japan, Fish numbers and Version 1. https://gyafun.jp/ln/en.html"]
theorem graham_lt_fishOne : graham < fishOne := by sorry

/-- The second version exceeds the first. -/
@[googol_edge "Fish, Googology in Japan, comparison among Fish numbers. https://gyafun.jp/ln/en.html"]
theorem fishOne_lt_fishTwo : fishOne < fishTwo := by sorry

/-- The third version exceeds the second. -/
@[googol_edge "Fish, Googology in Japan, comparison among Fish numbers. https://gyafun.jp/ln/en.html"]
theorem fishTwo_lt_fishThree : fishTwo < fishThree := by sorry

end Googology
