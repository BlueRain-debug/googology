import Googology.Catalog.BusyBeaver

/-!
# Busy beaver running times

The same halting machines compete on elapsed steps and on the number of ones they leave on the tape.
-/

namespace Googology.Beaver

/-- Count the transitions through and including the first one that enters halt. -/
noncomputable def steps (M : Machine n) (start : Fin n) : ℕ := by
  classical exact if h : ∃ t, (run M start t).state = none then Nat.find h else 0

private theorem ones_step_le (M : Machine n) (c : Config n) : ones (step M c) ≤ ones c + 1 := by
  rcases c with ⟨state, l, scan, r⟩
  cases state with
  | none => simp [step]
  | some q =>
    obtain ⟨mark, dir, next, h⟩ : ∃ m d s, M q scan = (m,d,s) := ⟨_, _, _, rfl⟩
    cases dir
    · cases l with
      | nil =>
        cases scan <;> cases mark <;> simp [step, ones, h]
        omega
      | cons a l => cases a <;> cases scan <;> cases mark <;> simp [step, ones, h] <;> omega
    · cases r with
      | nil =>
        cases scan <;> cases mark <;> simp [step, ones, h]
        omega
      | cons a r => cases a <;> cases scan <;> cases mark <;> simp [step, ones, h] <;> omega

theorem score_le_steps (M : Machine n) (start : Fin n) : score M start ≤ steps M start := by
  classical
  have bound (t : ℕ) : ones (run M start t) ≤ t := by
    induction t with
    | zero => simp [ones, run]
    | succ t ih => exact (ones_step_le _ _).trans (Nat.succ_le_succ ih)
  by_cases h : ∃ t, (run M start t).state = none
  · simp [score, steps, h, bound]
  · simp [score, steps, h]

end Googology.Beaver

namespace Googology

/-- S(n), also written BB(n) or BB₀(n), is the longest halting time of a binary n-state Turing machine
started on a blank, two-way infinite tape. Count the transition entering the separate halt
state. A nonhalting table contributes zero. Radó's other function Σ(n) counts final ones. -/
@[googol_node "Busy beaver time S({})"]
noncomputable def busyBeaverSteps : Fn
  | 0 => 0
  | n + 1 => ((Finset.univ.sup (fun M : Beaver.Machine (n + 1) => Beaver.steps M 0) : ℕ) : ℕ∞)

@[googol_edge] theorem busyBeaverSteps_finite : Fn.AllFinite busyBeaverSteps := by
  intro n
  cases n <;> exact ENat.natCast_ne_top _

/-- Each transition writes at most one new mark, even if it continues into the halt state. -/
@[googol_edge] theorem busyBeaver_le_steps : Fn.LeFrom 0 busyBeaver busyBeaverSteps := by
  intro n _
  cases n with
  | zero => rfl
  | succ n =>
    apply Nat.cast_le.mpr
    exact Finset.sup_le fun M _ => (Beaver.score_le_steps M 0).trans
      (Finset.le_sup (f := fun T : Beaver.Machine (n + 1) => Beaver.steps T 0) (Finset.mem_univ M))

end Googology
