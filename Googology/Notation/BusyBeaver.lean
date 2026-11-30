import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Radó's two-symbol Turing machines

Every table entry specifies a bit to print, a left or right shift, and either the next active
state or a halt. Two lists store the visited tape on either side, nearest square first.
Beyond either list the tape is blank. The final shift writes its bit before the machine halts.
-/

namespace Googology.Beaver

abbrev Machine (n : ℕ) := Fin n → Bool → Bool × Bool × Option (Fin n)

structure Config (n : ℕ) where
  state : Option (Fin n)
  left : List Bool
  scan : Bool
  right : List Bool

def step (M : Machine n) (c : Config n) : Config n :=
  match c.state with
  | none => c
  | some q =>
    let (mark, rightward, next) := M q c.scan
    if rightward then ⟨next, mark :: c.left, c.right.headD false, c.right.tail⟩
    else ⟨next, c.left.tail, c.left.headD false, mark :: c.right⟩

def run (M : Machine n) (start : Fin n) : ℕ → Config n
  | 0 => ⟨some start, [], false, []⟩
  | t + 1 => step M (run M start t)

def ones (c : Config n) : ℕ := c.left.count true + c.scan.toNat + c.right.count true

/-- A halting table scores the number of marked squares at its first halt.
Giving nonhalting tables zero leaves the maximum over halting tables unchanged. -/
noncomputable def score (M : Machine n) (start : Fin n) : ℕ := by
  classical
  exact if h : ∃ t, (run M start t).state = none then ones (run M start (Nat.find h)) else 0

theorem score_immediate {M : Machine n} {start : Fin n} {mark dir : Bool}
    (h : M start false = (mark, dir, none)) : score M start = mark.toNat := by
  classical
  have h1 : (run M start 1).state = none := by cases dir <;> simp [run, step, h]
  let halt : ∃ t, (run M start t).state = none := ⟨1, h1⟩
  have first : Nat.find halt = 1 := by
    have upper := Nat.find_min' halt h1
    have ne : Nat.find halt ≠ 0 := fun e => by
      have spec := Nat.find_spec halt
      rw [e] at spec
      contradiction
    omega
  simp only [score, dif_pos halt, first]
  cases dir <;> cases mark <;> simp [ones, run, step, h]

/-- A one-state machine that continues on a blank always moves into another blank in the same
direction. Its scan and the unvisited side of the tape are invariant. -/
private theorem score_continues {M : Machine 1} {mark dir : Bool}
    (h : M 0 false = (mark, dir, some 0)) : score M 0 = 0 := by
  classical
  have fresh (t : ℕ) : (run M 0 t).state = some 0 ∧ (run M 0 t).scan = false ∧
      (if dir then (run M 0 t).right else (run M 0 t).left) = [] := by
    induction t with
    | zero => cases dir <;> exact ⟨rfl, rfl, rfl⟩
    | succ t ih =>
      obtain ⟨q, scan, side⟩ := ih
      cases dir <;> simp_all [run, step]
  have never : ¬ ∃ t, (run M 0 t).state = none := by
    rintro ⟨t, ht⟩
    rw [(fresh t).1] at ht
    contradiction
  simp [score, never]

theorem score_one_le (M : Machine 1) : score M 0 ≤ 1 := by
  obtain ⟨mark, dir, next, h⟩ : ∃ m d q, M 0 false = (m, d, q) := by
    obtain ⟨m, d, q⟩ := M 0 false
    exact ⟨m, d, q, rfl⟩
  cases next with
  | none => rw [score_immediate h]; cases mark <;> decide
  | some q =>
    have e : q = 0 := Subsingleton.elim ..
    rw [e] at h
    rw [score_continues h]
    decide

end Googology.Beaver
