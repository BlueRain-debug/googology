import Googology.Catalog.Trees

/-!
# Kruskal’s weak tree function

A larger starting budget lets an unlabelled tree sequence grow longer.
-/

namespace Googology

/-- Kruskal's weak tree function tree(n) uses unlabelled rooted trees, represented with a
single possible vertex label. The ith tree may have i+n vertices, counting i from one.
No earlier tree may embed in a later one by an injection preserving lowest common ancestors.
Giroux (2026), Definitions 3–4. Uppercase TREE(n) uses n labels and a different size budget. -/
@[googol_node "Weak tree({})"]
noncomputable def weakTree : Fn := fun n => supOf fun m =>
  ∃ T : Fin m → LabelledTree 1, (∀ i, (T i).size ≤ i.val + 1 + n) ∧
    ∀ i j, i < j → ¬ (T i).Embeds (T j)

@[googol_edge] theorem weakTree_zero_eq_tree_one : weakTree 0 = tree 1 := rfl

@[googol_edge] theorem weakTree_mono : Monotone weakTree := by
  intro k l h
  apply supOf_le
  rintro m ⟨T, bound, bad⟩
  exact le_supOf ⟨T, fun i => (bound i).trans (Nat.add_le_add_left h _), bad⟩

/-- The two-vertex chain followed by a singleton is longest at budget one. -/
@[googol_edge] theorem weakTree_one : weakTree 1 = 2 := by
  change supOf _ = ((2 : ℕ) : ℕ∞)
  apply supOf_eq
  · let T : Fin 2 → LabelledTree 1 := ![.chain 1 0, .singleton 0]
    refine ⟨T, ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i j h
      have cases₂ : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1 := by decide
      obtain ⟨rfl, rfl⟩ := cases₂ i j h
      rintro ⟨f, _⟩
      exact (by decide : ¬ (T 0).size ≤ (T 1).size) (Fin.le_of_embedding f)
  · rintro m ⟨T, bound, bad⟩
    by_contra! h
    let a : Fin m := ⟨0, by omega⟩
    let b : Fin m := ⟨1, by omega⟩
    let c : Fin m := ⟨2, by omega⟩
    have ab : a < b := show (0 : ℕ) < 1 by decide
    have bc : b < c := show (1 : ℕ) < 2 by decide
    have small {i j : Fin m} (ij : i < j) : ¬ (T i).size ≤ 1 := fun s =>
      bad i j ij (LabelledTree.embeds_of_size_one s ⟨0, (T j).inhabited⟩ fun _ => Subsingleton.elim ..)
    have haMax : (T a).size ≤ 2 := bound a
    have ha : (T a).size = 2 := by have := small ab; omega
    have hb : 2 ≤ (T b).size := by have := small bc; omega
    exact bad a b ab (LabelledTree.embeds_of_size_two ha hb fun _ _ => Subsingleton.elim ..)

end Googology
