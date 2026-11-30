import Googology.Graph.Attr
import Googology.Notation.Fish

/-!
# Fish numbers · ふぃっしゅ数

Fish developed these numbers in the Japanese large-number community. Each starts with 3 and
the successor function and builds new functions by iteration. The definitions follow the
displayed formulas in the author's book *巨大数論*, §4.4.
-/

namespace Googology

/-- Fish number version 1 (ふぃっしゅ数バージョン1). A generalized Ackermann diagonal transforms a
pair consisting of a number and a function. A second transformation raises the number of times
the first is applied. After 63 of these outer steps, take the number in the pair.
Fish, *巨大数論*, §4.4.1. -/
@[googol_node "Fish number 1 (ふぃっしゅ数バージョン1)"]
noncomputable def fishOne : Num := ((Fish.next₁^[63] ((3, Nat.succ), Fish.step)).1.1 : ℕ)

/-- Fish number version 2 (ふぃっしゅ数バージョン2). At each outer step the updated transformer
also supplies a new function through its star. Take the number after 63 outer steps. This uses
the book's revised formula, which the author distinguishes from the original online version.
Fish, *巨大数論*, §4.4.2. -/
@[googol_node "Fish number 2 (ふぃっしゅ数バージョン2)"]
noncomputable def fishTwo : Num := ((Fish.next₂^[63] ((3, Nat.succ), Fish.diagonal)).1.1 : ℕ)

/-- Fish number version 3 (ふぃっしゅ数バージョン3). Apply the transformation ss(2) to the
successor function 63 times, then apply the resulting function 63 times to 3. This is the revised
F₃ in Fish's *巨大数論*, §4.4.3. -/
@[googol_node "Fish number 3 (ふぃっしゅ数バージョン3)"]
noncomputable def fishThree : Num :=
  let f := (Fish.star Fish.ssOne)^[63] Nat.succ
  (f^[63] 3 : ℕ)

@[googol_edge] theorem fishOne_finite : fishOne ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem fishTwo_finite : fishTwo ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem fishThree_finite : fishThree ≠ ⊤ := ENat.natCast_ne_top _

end Googology
