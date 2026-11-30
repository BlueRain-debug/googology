import Googology.Catalog.Goodstein
import Googology.Catalog.OracleBeaver
import Googology.Catalog.Trees

/-! # Eventual domination in the Busy Beaver hierarchy -/

namespace Googology

/-- Enumerate the finitely many admissible tree sequences of each length until the first empty
level. Kruskal's theorem guarantees termination, so ordinary Busy Beaver eventually exceeds TREE. -/
@[googol_edge "Aaronson, The Busy Beaver Frontier (2020), Proposition 3, applied to Friedman's finite TREE definition (FOM 273). https://scottaaronson.com/bb.pdf#page=5"]
theorem tree_eventuallyLT_busyBeaverSteps : Fn.EventuallyLT tree busyBeaverSteps := by sorry

/-- Running a Goodstein sequence to zero computes its length. Ordinary Busy Beaver therefore
exceeds that length at every sufficiently large input. -/
@[googol_edge "Aaronson, The Busy Beaver Frontier (2020), Proposition 3, applied to the total Goodstein length function (Kirby–Paris, Theorem 1). https://scottaaronson.com/bb.pdf#page=5"]
theorem goodstein_eventuallyLT_busyBeaverSteps : Fn.EventuallyLT goodstein busyBeaverSteps := by sorry

/-- A halting oracle can compute ordinary Busy Beaver, so its own Busy Beaver eventually exceeds it. -/
@[googol_edge "Aaronson, The Busy Beaver Frontier (2020), §3, Above and Below Busy Beaver. https://scottaaronson.com/bb.pdf#page=6"]
theorem busyBeaverSteps_eventuallyLT_oneJump : Fn.EventuallyLT busyBeaverSteps busyBeaverOneJump := by sorry

/-- A second-jump contestant can compute BB₁ and eventually outgrow it in running time. -/
@[googol_edge "Aaronson, The Busy Beaver Frontier (2020), §3, paragraph introducing SUPERHALT. https://scottaaronson.com/bb.pdf#page=6"]
theorem busyBeaverOneJump_eventuallyLT_twoJumps : Fn.EventuallyLT busyBeaverOneJump busyBeaverTwoJumps := by sorry

/-- The third-jump Busy Beaver eventually exceeds the second-jump Busy Beaver at the same input. -/
@[googol_edge "Aaronson, The Busy Beaver Frontier (2020), §3, finite iteration of the halting oracle. https://scottaaronson.com/bb.pdf#page=6"]
theorem busyBeaverTwoJumps_eventuallyLT_threeJumps : Fn.EventuallyLT busyBeaverTwoJumps busyBeaverThreeJumps := by sorry

/-- The oracle at ω includes the fourth jump, which suffices to compute BB₃. Its Busy Beaver
therefore eventually exceeds BB₃. -/
@[googol_edge "Aaronson, The Busy Beaver Frontier (2020), §3, extension through the computable ordinals. https://scottaaronson.com/bb.pdf#page=6"]
theorem busyBeaverThreeJumps_eventuallyLT_omega : Fn.EventuallyLT busyBeaverThreeJumps busyBeaverOmega := by sorry

end Googology
