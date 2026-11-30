import Googology.Catalog.Graham
import Googology.Catalog.Moser

/-!
# Comparisons stated in the literature and not yet proved here

Each one is a statement with `sorry` and a source. The export marks it as "claimed", apart from the
proved edges. Once it has a proof, it moves to `Googology/Catalog`.
-/

namespace Googology

/-- Moser's number is smaller than Graham's number. -/
@[googol_edge "Wikipedia, “Steinhaus–Moser notation”"]
theorem moser_lt_graham : moser < graham := sorry

end Googology
