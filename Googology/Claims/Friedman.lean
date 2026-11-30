import Googology.Catalog.Trees
import Googology.Catalog.Subcubic
import Googology.Catalog.LongSequences
import Googology.Catalog.Graham

/-! # Friedman's published comparisons and finiteness results -/

namespace Googology

/-- The finite form of labelled Kruskal bounds every admissible sequence length. -/
@[googol_edge "Harvey Friedman, FOM 273, existence of TREE[k]. https://fomarchive.ugent.be/2006-March/010279.html"]
theorem tree_allFinite : Fn.AllFinite tree := by sorry

/-- The subcubic graph theorem gives a finite bound at every vertex budget. -/
@[googol_edge "Harvey Friedman, FOM 274, Theorem 1 and definition of SSCG. https://www.fomarchive.ugent.be/2006-April/010305.html"]
theorem sscg_allFinite : Fn.AllFinite sscg := by sorry

/-- Friedman's finite word problem has a longest admissible word over every finite alphabet. -/
@[googol_edge "Harvey Friedman, Long Finite Sequences, JCTA 95 (2001), Theorem 1.2. https://doi.org/10.1006/jcta.2000.3154"]
theorem friedmanN_allFinite : Fn.AllFinite friedmanN := by sorry

/-- The three-letter word problem stays below Graham's number. -/
@[googol_edge "Harvey Friedman, n(3) < Graham's number < n(4) < TREE[3] (2006). https://fomarchive.ugent.be/2006-March/010290.html"]
theorem friedmanN_three_lt_graham : friedmanN 3 < graham := by sorry

/-- A fourth letter pushes the maximum word length beyond Graham's number. -/
@[googol_edge "Harvey Friedman, n(3) < Graham's number < n(4) < TREE[3] (2006). https://fomarchive.ugent.be/2006-March/010290.html"]
theorem graham_lt_friedmanN_four : graham < friedmanN 4 := by sorry

/-- TREE(3) exceeds the maximum word length on four letters. -/
@[googol_edge "Harvey Friedman, n(3) < Graham's number < n(4) < TREE[3] (2006). https://fomarchive.ugent.be/2006-March/010290.html"]
theorem friedmanN_four_lt_tree_three : friedmanN 4 < tree 3 := by sorry

/-- Friedman compares the thirteen-extra-vertex subcubic graph number directly with TREE(3). -/
@[googol_edge "Harvey Friedman, FOM 274, concluding comparison of SSCG(13) with TREE[3]. https://www.fomarchive.ugent.be/2006-April/010305.html"]
theorem tree_three_lt_sscg_thirteen : tree 3 < sscg 13 := by sorry

/-- Goucher strengthens the comparison to graphs with only three extra vertices. -/
@[googol_edge "Adam P. Goucher, Fast-growing functions revisited (2020), Theorem 4. https://cp4space.hatsya.com/2020/07/24/fast-growing-functions-revisited/"]
theorem tree_three_lt_sscg_three : tree 3 < sscg 3 := by sorry

end Googology
