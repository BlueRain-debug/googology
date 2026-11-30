import Googology.Catalog.Goodstein
import Googology.Catalog.FriedmanBounds
import Googology.Catalog.CubeRamsey
import Googology.Catalog.Skewes
import Googology.Catalog.BusyBeaverSteps
import Googology.Catalog.TreeIterations

/-! # Results recorded from the mathematical literature -/

namespace Googology

@[googol_edge "R. L. Goodstein, On the restricted ordinal theorem (1944), pp. 34–35, with bases 2,3,… . https://doi.org/10.2307/2268019"]
theorem goodstein_finite : Fn.AllFinite goodstein := by sorry

/-- Caicedo's one-based zero index at 4 is 3·2^402653211 − 2. Subtract one to count steps. -/
@[googol_edge "Andrés Caicedo, Goodstein’s function (2007), §1.1 after Theorem 1.6. https://andrescaicedo.wordpress.com/wp-content/uploads/2008/04/goodstein.pdf#page=4"]
theorem googol_lt_goodstein_four : googol < goodstein 4 := by sorry

@[googol_edge "Caicedo, Goodstein’s function, Theorem 1.11 and its example G(4) = f_ω(3) − 2, with the first term indexed 1. https://andrescaicedo.wordpress.com/wp-content/uploads/2008/04/goodstein.pdf#page=6"]
theorem goodstein_four_lt_wainer : goodstein 4 < wainerOmega 3 := by sorry

@[googol_edge "Caicedo, Goodstein’s function, §1.1, pp. 4–5 of the manuscript: even the digit count of G(5) exceeds G(4). https://andrescaicedo.wordpress.com/wp-content/uploads/2008/04/goodstein.pdf#page=4"]
theorem goodstein_four_lt_five : goodstein 4 < goodstein 5 := by sorry

@[googol_edge "Friedman, Long Finite Sequences, Theorem 1.6. https://doi.org/10.1006/jcta.2000.3154"]
theorem friedmanN_two : friedmanN 2 = 11 := by sorry

@[googol_edge "Friedman, Long Finite Sequences, §6, Dougherty’s computations after Theorem 6.7. https://doi.org/10.1006/jcta.2000.3154"]
theorem friedmanM_two : friedmanM 2 = 31 := by sorry

@[googol_edge "Friedman, Long Finite Sequences, §6, Dougherty’s computations after Theorem 6.7. https://doi.org/10.1006/jcta.2000.3154"]
theorem friedmanM_three : friedmanM 3 = 199 := by sorry

@[googol_edge "Friedman, Long Finite Sequences, §6, Dougherty’s witness immediately before Theorem 6.8. https://doi.org/10.1006/jcta.2000.3154"]
theorem friedmanM_four_lower : 187205 ≤ friedmanM 4 := by sorry

@[googol_edge "Friedman, Long Finite Sequences, Theorem 6.7. https://doi.org/10.1006/jcta.2000.3154"]
theorem friedmanBinary_lt_m83 : friedmanBinaryBound < friedmanM 83 := by sorry

@[googol_edge "Friedman, Long Finite Sequences, Theorem 6.8, bound from Dougherty’s long special sequence. https://doi.org/10.1006/jcta.2000.3154"]
theorem dougherty_lt_friedmanN_three : doughertyBound < friedmanN 3 := by sorry

@[googol_edge "Harvey Friedman, FOM, 29 March 2006, diagonal A and the A(L)-fold iterate with L ≥ 187196. https://fomarchive.ugent.be/2006-March/010290.html"]
theorem iteratedBound_lt_friedmanN_four : friedmanFourBound < friedmanN 4 := by sorry

@[googol_edge "Friedman, Long Finite Sequences, Lemma 5.3. https://doi.org/10.1006/jcta.2000.3154"]
theorem friedmanF_le_n_shift : Fn.LeAffine 1 1 7 friedmanF friedmanN := by sorry

@[googol_edge "Friedman, Long Finite Sequences, §6, Theorem 6.5 with k + 1 = 2. https://doi.org/10.1006/jcta.2000.3154"]
theorem friedmanM_finite : Fn.AllFinite friedmanM := by sorry

@[googol_edge "Friedman, Long Finite Sequences, Lemma 5.3 and Theorem 1.2. https://doi.org/10.1006/jcta.2000.3154"]
theorem friedmanF_finite : Fn.AllFinite friedmanF := by sorry

@[googol_edge "Friedman, Long Finite Sequences, Theorem 2.3. https://doi.org/10.1006/jcta.2000.3154"]
theorem friedmanVector_finite : Fn.AllFinite friedmanVector := by sorry

@[googol_edge "Graham and Rothschild, Ramsey’s theorem for n-parameter sets (1971), Corollary 12. https://doi.org/10.1090/S0002-9947-1971-0284352-8"]
theorem grahamDimension_finite : Fn.AllFinite grahamDimension := by sorry

@[googol_edge "Lavrov, Lee and Mackey, author manuscript, abstract and §1.1; transcription of the 1971 bound. https://arxiv.org/abs/1304.6910"]
theorem grahamDimension_two_le_original : grahamDimension 2 ≤ grahamRothschild := by sorry

@[googol_edge "Lavrov, Lee and Mackey, Improved upper and lower bounds on a geometric Ramsey problem, §1.3, bound after Theorem 1.3. https://doi.org/10.1016/j.ejc.2014.06.003"]
theorem grahamDimension_two_le_lavrov : grahamDimension 2 ≤ lavrovBound := by sorry

@[googol_edge "Lavrov, Lee and Mackey, Theorem 1.2 with d = 1. https://arxiv.org/pdf/1304.6910#page=3"]
theorem ticTacToe_one_lt_cube_two : ticTacToe 1 < grahamDimension 2 := by sorry

@[googol_edge "Lipka, Further improving of upper bound on a geometric Ramsey problem, Lemma 6. https://arxiv.org/abs/1905.05617"]
theorem ticTacToe_six_lt_lipka : ticTacToe 6 < lipkaBound := by sorry

@[googol_edge "Lipka, Lemma 6 and proof of Theorem 1. https://arxiv.org/abs/1905.05617"]
theorem grahamDimension_two_lt_lipka : grahamDimension 2 < lipkaBound := by sorry

/-- Skewes gives a strict real inequality. Rounding the left side up gives a weak integer bound. -/
@[googol_edge "Skewes (1955), Part II, final estimate on p. 69. https://doi.org/10.1112/plms/s3-5.1.48"]
theorem skewesUnconditional_le_decimal : skewesUnconditional ≤ skewesDecimal := by sorry

@[googol_edge "Blanchard et al., Determination of the fifth Busy Beaver value, Theorem 1.1 (Coq-BB5). https://arxiv.org/abs/2509.12337"]
theorem busyBeaverSteps_five : busyBeaverSteps 5 = 47176870 := by sorry

@[googol_edge "Blanchard et al., Table 1 and Appendix B, six-state two-symbol machine. https://arxiv.org/abs/2509.12337"]
theorem pentation_five_lt_beaver_six : binaryPentation 5 < busyBeaverSteps 6 := by sorry

@[googol_edge "Mark Giroux, A Lower Bound for Kruskal’s Weak Tree Function, §1 and Definition 4; Kruskal’s tree theorem with finite branching up to isomorphism. https://arxiv.org/abs/2601.19658"]
theorem weakTree_finite : Fn.AllFinite weakTree := by sorry

@[googol_edge "Mark Giroux, A Lower Bound for Kruskal’s Weak Tree Function, Proposition 7. https://arxiv.org/abs/2601.19658"]
theorem weakTree_two : weakTree 2 = 5 := by sorry

@[googol_edge "Mark Giroux, A Lower Bound for Kruskal’s Weak Tree Function, Theorem 8. https://arxiv.org/abs/2601.19658"]
theorem weakTree_three_lower : 844424930131960 ≤ weakTree 3 := by sorry

@[googol_edge "Adam P. Goucher, Fast-growing functions revisited (2020), Theorem 1. https://cp4space.hatsya.com/2020/07/24/fast-growing-functions-revisited/"]
theorem goucherTreeBound_lt_tree_three : goucherTreeBound < tree 3 := by sorry

@[googol_edge "Goucher, Fast-growing functions revisited, Theorem 4 and successive coloured-tree sequences in its proof. https://cp4space.hatsya.com/2020/07/24/fast-growing-functions-revisited/"]
theorem tree_three_lt_goucherGraphBound : tree 3 < goucherGraphBound := by sorry

@[googol_edge "Goucher, Fast-growing functions revisited, Theorem 4. https://cp4space.hatsya.com/2020/07/24/fast-growing-functions-revisited/"]
theorem goucherGraphBound_lt_sscg_three : goucherGraphBound < sscg 3 := by sorry

@[googol_edge "Goucher, Fast-growing functions revisited, proof of Theorem 4, explicit H-sequence for SSCG(2). https://cp4space.hatsya.com/2020/07/24/fast-growing-functions-revisited/"]
theorem subcubicSequenceBound_le_sscg_two : subcubicSequenceBound ≤ sscg 2 := by sorry

end Googology
