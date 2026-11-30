import Googology.Catalog.BusyBeaver
import Googology.Catalog.Bowers

/-! # Busy beaver scores -/

namespace Googology

/-- The five-state productivity champion leaves 4,098 marked squares at halt. -/
@[googol_edge "Blanchard et al., Determination of the fifth Busy Beaver value, Theorem 6.1 (productivity). https://arxiv.org/abs/2509.12337"]
theorem busyBeaver_five : busyBeaver 5 = 4098 := by sorry

/-- Kropitz's six-state machine of May 2022 halts with more than 10↑↑15 ones. In particular the
maximum score at six states is above the decker, 10↑↑10. -/
@[googol_edge "Pascal Michel, Behavior of Busy Beavers, analysis of the May 2022 Kropitz machine. https://bbchallenge.org/~pascal.michel/beh.html"]
theorem decker_lt_busyBeaver_six : decker < busyBeaver 6 := by sorry

end Googology
