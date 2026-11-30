import Mathlib.Order.Fin.Basic
import Mathlib.Logic.Embedding.Basic

/-!
# Finite labelled rooted trees

The vertices are numbered only to give them a finite carrier. The order is ancestry, with the
root least. Binary meets are lowest common ancestors. In a finite nonempty meet-semilattice
there is a least element, and linearly ordered ancestor sets give each non-root vertex a unique
parent. Conversely the ancestor order of any finite rooted tree has these properties.
-/

namespace Googology

structure LabelledTree (k : ℕ) where
  size : ℕ
  inhabited : 0 < size
  ancestry : SemilatticeInf (Fin size)
  ancestors_linear : ∀ x y z, ancestry.le x z → ancestry.le y z → ancestry.le x y ∨ ancestry.le y x
  label : Fin size → Fin k

namespace LabelledTree

/-- Friedman requires the embedding to preserve labels and binary meets.
The image of the root may be any vertex of the target. -/
def Embeds (S T : LabelledTree k) : Prop :=
  ∃ f : Fin S.size ↪ Fin T.size,
    (∀ x, T.label (f x) = S.label x) ∧
    ∀ x y, f (S.ancestry.inf x y) = T.ancestry.inf (f x) (f y)

/-- A sequence indexed from zero in Lean, with at most one vertex at its first position. -/
def Admissible (k m : ℕ) : Prop :=
  ∃ T : Fin m → LabelledTree k, (∀ i, (T i).size ≤ i.val + 1) ∧
    ∀ i j, i < j → ¬ (T i).Embeds (T j)

def chain (n : ℕ) (color : Fin k) : LabelledTree k where
  size := n + 1
  inhabited := Nat.zero_lt_succ n
  ancestry := inferInstance
  ancestors_linear := fun x y _ _ _ => le_total x y
  label := fun _ => color

abbrev singleton (color : Fin k) : LabelledTree k := chain 0 color

/-- A one-vertex source embeds wherever its colour occurs. -/
theorem embeds_of_size_one {S T : LabelledTree k} (hs : S.size ≤ 1)
    (v : Fin T.size) (color : ∀ x, T.label v = S.label x) : S.Embeds T := by
  refine ⟨⟨fun _ => v, fun x y _ => Fin.ext (by have := x.isLt; have := y.isLt; omega)⟩,
    color, ?_⟩
  intro x y
  letI := T.ancestry
  exact (inf_idem v).symm

/-- In any tree with two distinct vertices, their meet and at least one of them are distinct
comparable vertices. -/
private theorem comparable_pair (T : LabelledTree k) (h : 2 ≤ T.size) :
    ∃ u v : Fin T.size, u ≠ v ∧ T.ancestry.le u v := by
  let x : Fin T.size := ⟨0, by omega⟩
  let y : Fin T.size := ⟨1, by omega⟩
  by_cases he : T.ancestry.inf x y = x
  · exact ⟨x, y, fun h => by have := congrArg Fin.val h; contradiction, (@inf_eq_left _ T.ancestry x y).mp he⟩
  · exact ⟨T.ancestry.inf x y, x, he, T.ancestry.inf_le_left x y⟩

private theorem fin_two_cases {n : ℕ} (hn : n = 2) (s t x : Fin n) (hst : s ≠ t) :
    x = s ∨ x = t := by
  subst n
  exact (by decide : ∀ a b c : Fin 2, a ≠ b → c = a ∨ c = b) s t x hst

private theorem meet_self (L : SemilatticeInf α) (x : α) : L.inf x x = x := @inf_idem _ L x

private theorem meet_left (L : SemilatticeInf α) {x y : α} (h : L.le x y) : L.inf x y = x :=
  (@inf_eq_left _ L x y).mpr h

private theorem meet_right (L : SemilatticeInf α) {x y : α} (h : L.le x y) : L.inf y x = x :=
  (@inf_eq_right _ L y x).mpr h

/-- A monochromatic two-vertex tree embeds into any tree with at least two vertices of which
every vertex has the same colour as the source. -/
theorem embeds_of_size_two {S T : LabelledTree k} (hs : S.size = 2) (ht : 2 ≤ T.size)
    (color : ∀ x y, T.label y = S.label x) : S.Embeds T := by
  obtain ⟨s, t, hst, hle⟩ := comparable_pair S hs.ge
  obtain ⟨u, v, huv, huvle⟩ := comparable_pair T ht
  have cases₂ (x : Fin S.size) := fin_two_cases hs s t x hst
  let f (x : Fin S.size) := if x = s then u else v
  have imgS : f s = u := by simp [f]
  have imgT : f t = v := by simp [f, hst.symm]
  refine ⟨⟨f, ?_⟩, fun x => color x (f x), ?_⟩
  · intro x y h
    rcases cases₂ x with hx | hx <;> rcases cases₂ y with hy | hy <;> rw [hx, hy] at h ⊢
    · exact (huv (imgS.symm.trans (h.trans imgT))).elim
    · exact (huv (imgS.symm.trans (h.symm.trans imgT))).elim
  · intro x y
    change f (S.ancestry.inf x y) = T.ancestry.inf (f x) (f y)
    rcases cases₂ x with hx | hx <;> rcases cases₂ y with hy | hy <;> rw [hx, hy] <;>
      simp only [meet_self, meet_left S.ancestry hle, meet_right S.ancestry hle, imgS, imgT,
        meet_left T.ancestry huvle, meet_right T.ancestry huvle]

end LabelledTree
end Googology
