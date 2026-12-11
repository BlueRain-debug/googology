import Googology.Catalog.Subcubic
import Googology.Graph.Attr
import Googology.Notation.Goodstein
import Googology.Notation.FirstWitness
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Goodstein sequences and Löb–Wainer levels

Count the steps in a hereditary base-change process and compare them with the fast-growing hierarchy.
-/

namespace Googology

/-- The number of base-change-and-subtract steps from n to zero, starting in hereditary base
two. At each step increase the base by one everywhere, including in exponents, then subtract one.
For example 3, 3, 3, 2, 1, 0 takes five steps. Goodstein proved termination in 1944.
Caicedo numbers the initial term 1, so his G(n) is one greater than this count. In his
calculation the start 4 takes 3 · 2^402653211 − 3 steps under our convention. -/
@[googol_node "Goodstein G({})"]
noncomputable def goodstein : Fn := fun n => firstWitness fun t => Goodstein.term n t = 0

@[googol_edge] theorem goodstein_zero : goodstein 0 = 0 :=
  firstWitness_eq rfl (by omega)

@[googol_edge] theorem goodstein_one : goodstein 1 = 1 := by
  apply firstWitness_eq (n := 1)
  · decide +kernel
  · intro k hk
    interval_cases k
    decide

@[googol_edge] theorem goodstein_two : goodstein 2 = 3 := by
  apply firstWitness_eq (n := 3)
  · decide +kernel
  · intro k hk
    interval_cases k <;> decide +kernel

@[googol_edge] theorem goodstein_three : goodstein 3 = 5 := by
  apply firstWitness_eq (n := 5)
  · decide +kernel
  · intro k hk
    interval_cases k <;> decide +kernel

/-- The first limit level of the Löb–Wainer hierarchy in Caicedo’s convention.
Start with successor. At a successor level iterate the preceding function n times from n.
At ω use the nth finite level at n. -/
@[googol_node "Löb–Wainer f_{ω}({})"]
def wainerOmega : Fn := fun n => (Wainer.block 1 n : ℕ)

/-- The level immediately after ω. Iterate f_ω exactly n times from n
(Caicedo, Definition 1.7). -/
@[googol_node "Löb–Wainer f_{ω+1}({})"]
def wainerOmegaSucc : Fn := fun n => (Wainer.rise (Wainer.block 1) 1 n : ℕ)

/-- At ω² the nth fundamental-sequence term is ω·n. Evaluate that level at n.
Each limit ω·(q+1) first descends to ω·q+n at argument n (Caicedo, Definition 1.7). -/
@[googol_node "Löb–Wainer f_{ω²}({})"]
def wainerOmegaSquared : Fn := fun n => (Wainer.block n n : ℕ)

@[googol_edge] theorem wainerOmega_le_succ : Fn.LeFrom 1 wainerOmega wainerOmegaSucc :=
  fun n hn => Nat.cast_le.mpr (Wainer.le_first_successor n hn)

/-- A single edge on two vertices. -/
private abbrev edgePair : SubcubicGraph where
  size := 2
  graph := {
    Adj := fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
    symm := ⟨by rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
    loopless := ⟨by rintro x (⟨h, _⟩ | ⟨h, _⟩) <;> omega⟩ }
  subcubic := by
    intro v
    apply (Set.ncard_le_one_iff_subsingleton.mpr ?_).trans (by decide : (1 : ℕ) ≤ 3)
    intro x hx y hy
    fin_cases v <;> fin_cases x <;> fin_cases y <;>
      simp_all [SimpleGraph.neighborSet]

private theorem edgePair_not_embeds_edgeless (n : ℕ) :
    ¬ edgePair.Embeds (SubcubicGraph.edgeless n) := by
  rintro ⟨f, path, hp, _⟩
  let e : edgePair.Edge := ⟨(0, 1), by decide⟩
  have hn : ¬ (path e).Nil := by
    intro hnil
    have h : f 0 = f 1 := (hp e).nil_iff_eq.mp hnil
    exact (by decide : (0 : Fin 2) ≠ 1) (f.injective h)
  exact (path e).adj_snd hn

/-- Six graphs with sizes 4, 3, 2, 2, 1, 0. The middle edge cannot embed into the next
edgeless graph; every other pair is separated by its number of vertices. -/
@[googol_edge]
theorem six_le_sscg_three : 6 ≤ sscg 3 := by
  apply le_supOf
  let G : Fin 6 → SubcubicGraph :=
    ![.edgeless 4, .edgeless 3, edgePair, .edgeless 2, .edgeless 1, .edgeless 0]
  refine ⟨G, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro i j hij hemb
    fin_cases i <;> fin_cases j
    all_goals dsimp [G] at hij hemb
    all_goals try {
      obtain ⟨f, _⟩ := hemb
      have h := Fin.le_of_injective f f.injective
      dsimp [edgePair, SubcubicGraph.edgeless] at h
      omega }
    exact edgePair_not_embeds_edgeless 2 hemb

/-- `G(3) = 5`, while the six-graph witness gives `6 ≤ SSCG(3)`. -/
@[googol_edge]
theorem goodstein_three_lt_sscg_three : goodstein 3 < sscg 3 := by
  rw [goodstein_three]
  exact (by decide : (5 : ℕ∞) < 6).trans_le six_le_sscg_three

@[googol_edge] theorem wainerOmega_finite : Fn.AllFinite wainerOmega := fun _ => ENat.natCast_ne_top _
@[googol_edge] theorem wainerOmegaSucc_finite : Fn.AllFinite wainerOmegaSucc := fun _ => ENat.natCast_ne_top _
@[googol_edge] theorem wainerOmegaSquared_finite : Fn.AllFinite wainerOmegaSquared := fun _ => ENat.natCast_ne_top _

end Googology
