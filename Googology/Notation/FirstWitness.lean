import Googology.Graph.Basic

namespace Googology

/-- The least natural number satisfying P, with ⊤ for a predicate without witnesses. -/
noncomputable def firstWitness (P : ℕ → Prop) : Num := by
  classical
  exact if h : ∃ n, P n then (Nat.find h : ℕ) else ⊤

theorem firstWitness_eq {P : ℕ → Prop} {n : ℕ} (hn : P n) (hmin : ∀ k < n, ¬ P k) :
    firstWitness P = (n : ℕ) := by
  classical
  let h : ∃ k, P k := ⟨n, hn⟩
  simp only [firstWitness, dite_eq_left h, Nat.cast_inj]
  exact le_antisymm (Nat.find_min' h hn)
    (Nat.le_of_not_gt fun lt => hmin _ lt (Nat.find_spec h))

theorem firstWitness_le {P : ℕ → Prop} {n : ℕ} (hn : P n) : firstWitness P ≤ (n : ℕ) := by
  classical
  let h : ∃ k, P k := ⟨n, hn⟩
  simpa [firstWitness, dite_eq_left h] using Nat.find_min' h hn

end Googology
