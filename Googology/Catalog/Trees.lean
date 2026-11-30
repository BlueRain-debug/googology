import Googology.Graph.Attr
import Googology.Notation.LabelledTree
import Mathlib.Data.Fin.Pigeonhole
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Friedman's labelled trees

A single extra colour changes the problem dramatically. One colour allows just one tree. With
three colours, even Graham's number is smaller than the longest admissible sequence.
-/

namespace Googology

/-- TREE(n) is the greatest length of a sequence of finite rooted trees with n possible vertex
colours. Tree i has at most i vertices, starting at i = 1. No earlier tree may embed into a later
one by an injection preserving colours and lowest common ancestors. TREE(3) uses just three
colours. With zero colours there are no trees, so only the empty sequence is allowed.
Harvey Friedman, FOM 272 and 273 (March 2006), defines this finite form of Kruskal's theorem. -/
@[googol_node "TREE({})"]
noncomputable def tree : Fn := fun k => supOf (LabelledTree.Admissible k)

/-- With no colour the first tree cannot be labelled. -/
@[googol_edge]
theorem tree_zero : tree 0 = 0 := by
  apply le_antisymm _ zero_le
  apply supOf_le
  intro m ⟨T, _, _⟩
  cases m with
  | zero => simp
  | succ m => exact Fin.elim0 ((T 0).label ⟨0, (T 0).inhabited⟩)

/-- One singleton is possible, and it embeds into every later tree with the same sole colour. -/
@[googol_edge]
theorem tree_one : tree 1 = 1 := by
  change supOf _ = ((1 : ℕ) : ℕ∞)
  apply supOf_eq
  · exact ⟨fun _ => .singleton 0, fun _ => Nat.le_add_left 1 _, fun i j h => by
      have := i.isLt; have := j.isLt; exact (by omega : False).elim⟩
  · intro m ⟨T, bound, bad⟩
    by_contra! h
    let i : Fin m := ⟨0, by omega⟩
    let j : Fin m := ⟨1, by omega⟩
    exact bad i j (show (0 : ℕ) < 1 by decide)
      (LabelledTree.embeds_of_size_one (bound i) ⟨0, (T j).inhabited⟩ fun _ => Subsingleton.elim ..)


/-- A red vertex, a blue pair and a blue vertex witness length three. In any longer sequence the
red colour of the first vertex is excluded, and the two-vertex tree forces the next tree to be a
singleton. This uses the embedding and size rules as stated in Friedman's definition. -/
@[googol_edge]
theorem tree_two : tree 2 = 3 := by
  change supOf _ = ((3 : ℕ) : ℕ∞)
  apply supOf_eq
  · let T : Fin 3 → LabelledTree 2 := ![.singleton 0, .chain 1 1, .singleton 1]
    refine ⟨T, ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i j h emb
      have pairs : ∀ i j : Fin 3, i < j →
          (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by decide
      rcases pairs i j h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals obtain ⟨f, colors, _⟩ := emb
      · exact (by decide : (1 : Fin 2) ≠ 0) (colors (0 : Fin 1))
      · exact (by decide : (1 : Fin 2) ≠ 0) (colors (0 : Fin 1))
      · exact (by decide : ¬ 2 ≤ 1) (Fin.le_of_embedding f)
  · rintro m ⟨T, bound, bad⟩
    by_contra! h
    let a : Fin m := ⟨0, by omega⟩
    let b : Fin m := ⟨1, by omega⟩
    let c : Fin m := ⟨2, by omega⟩
    let d : Fin m := ⟨3, by omega⟩
    let root : Fin (T a).size := ⟨0, (T a).inhabited⟩
    have hs : (T a).size ≤ 1 := bound a
    have excluded (j : Fin m) (hj : a < j) (y : Fin (T j).size) :
        (T j).label y ≠ (T a).label root := by
      intro he
      apply bad a j hj (LabelledTree.embeds_of_size_one hs y ?_)
      intro x
      have hx : x = root := Fin.ext (by have := x.isLt; change x.val = 0; omega)
      rwa [hx]
    have onlyTwo : ∀ x y r : Fin 2, x ≠ r → y ≠ r → x = y := by decide
    have same {i j : Fin m} (hi : a < i) (hj : a < j) (x : Fin (T i).size) (y : Fin (T j).size) :=
      onlyTwo _ _ _ (excluded j hj y) (excluded i hi x)
    have ab : a < b := Nat.zero_lt_one
    have ac : a < c := Nat.zero_lt_succ _
    have ad : a < d := Nat.zero_lt_succ _
    have bc : b < c := Nat.lt_succ_self _
    have cd : c < d := Nat.lt_succ_self _
    by_cases small : (T b).size ≤ 1
    · exact bad b c bc (LabelledTree.embeds_of_size_one small ⟨0, (T c).inhabited⟩
          fun x => same ab ac x _)
    · have hb : (T b).size ≤ 2 := bound b
      by_cases two : 2 ≤ (T c).size
      · exact bad b c bc (LabelledTree.embeds_of_size_two (by omega) two (same ab ac))
      · exact bad c d cd (LabelledTree.embeds_of_size_one (by omega) ⟨0, (T d).inhabited⟩
            fun x => same ac ad x _)

/-- Adding colours leaves every old sequence available, with the same embeddings. -/
@[googol_edge]
theorem tree_monotone : Monotone tree := by
  intro k l h
  apply supOf_le
  rintro m ⟨T, bound, bad⟩
  let recolor (S : LabelledTree k) : LabelledTree l :=
    { S with label := fun x => (S.label x).castLE h }
  refine le_supOf ⟨fun i => recolor (T i), bound, ?_⟩
  rintro i j hij ⟨f, colors, meets⟩
  exact bad i j hij ⟨f, fun x => Fin.ext (congrArg (Fin.val : Fin l → ℕ) (colors x)), meets⟩

end Googology
