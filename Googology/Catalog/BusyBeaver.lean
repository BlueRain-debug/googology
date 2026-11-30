import Googology.Graph.Attr
import Googology.Notation.BusyBeaver

/-!
# Radó's busy beaver

A contestant is a binary Turing machine started on an all-zero tape. Radó scores it by how
many ones remain when it halts. His other function S(n) measures elapsed steps.
-/

namespace Googology

/-- Σ(n) is the largest number of ones left on an initially blank, two-way infinite tape by a
halting n-state, two-symbol Turing machine. The halt state is separate from the n active states.
Each transition writes, moves one square, and selects a state or halts. Every input has a finite
maximum, though no algorithm computes all of them. We set Σ(0) = 0 for the empty competition.
Tibor Radó, *On Non-Computable Functions* (1962), §III. -/
@[googol_node "Busy beaver Σ({})"]
noncomputable def busyBeaver : Fn
  | 0 => 0
  | n + 1 => ((Finset.univ.sup (fun M : Beaver.Machine (n + 1) => Beaver.score M 0) : ℕ) : ℕ∞)

/-- A fixed number of states admits only finitely many transition tables. Each contributes one
natural-number score, so their maximum is a natural number. -/
@[googol_edge]
theorem busyBeaver_allFinite : Fn.AllFinite busyBeaver := by
  intro n
  cases n with
  | zero => exact ENat.natCast_ne_top 0
  | succ n => exact ENat.natCast_ne_top _

private theorem max_eq_one {α : Type*} [Fintype α] (f : α → ℕ) (winner : α)
    (upper : ∀ x, f x ≤ 1) (wins : f winner = 1) : Finset.univ.sup f = 1 :=
  le_antisymm (Finset.sup_le fun x _ => upper x)
    (wins.ge.trans (Finset.le_sup (f := f) (Finset.mem_univ winner)))

/-- A one-state machine can print one and halt. Continuing on a blank would run forever. -/
@[googol_edge]
theorem busyBeaver_one : busyBeaver 1 = 1 := by
  change ((Finset.univ.sup (fun M : Beaver.Machine 1 => Beaver.score M 0) : ℕ) : ℕ∞) = ((1 : ℕ) : ℕ∞)
  apply Nat.cast_inj.mpr
  let printAndHalt : Beaver.Machine 1 := fun _ _ => (true, true, none)
  exact max_eq_one (fun M : Beaver.Machine 1 => Beaver.score M 0) printAndHalt Beaver.score_one_le
    (Beaver.score_immediate (mark := true) (dir := true) rfl)

end Googology
