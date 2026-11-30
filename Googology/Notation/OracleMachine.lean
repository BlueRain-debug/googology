import Googology.Notation.BusyBeaver
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Pairing

/-!
# Binary machines with a decision oracle

An ordinary transition writes and moves as in Radó's model. A query reads a natural number
in binary from the head rightwards, least significant bit first, with blank zeroes beyond
the visited tape. It takes one step, keeps the tape and head in place, and selects the
destination for the oracle's answer. All machines start in state zero on a blank tape.
-/

namespace Googology.OracleBeaver

abbrev Oracle := ℕ → Bool
abbrev Action (n : ℕ) :=
  Sum (Bool × Bool × Option (Fin n)) (Option (Fin n) × Option (Fin n))
abbrev Machine (n : ℕ) := Fin n → Bool → Action n

def queryNumber (c : Beaver.Config n) : ℕ :=
  (c.scan :: c.right).foldr (fun bit rest => bit.toNat + 2 * rest) 0

def step (oracle : Oracle) (M : Machine n) (c : Beaver.Config n) : Beaver.Config n :=
  match c.state with
  | none => c
  | some q =>
    match M q c.scan with
    | .inl move => Beaver.step (fun _ _ => move) c
    | .inr (no, yes) => { c with state := if oracle (queryNumber c) then yes else no }

def run (oracle : Oracle) (M : Machine n) (start : Fin n) : ℕ → Beaver.Config n
  | 0 => ⟨some start, [], false, []⟩
  | t + 1 => step oracle M (run oracle M start t)

def Halts (oracle : Oracle) (M : Machine n) (start : Fin n) : Prop :=
  ∃ t, (run oracle M start t).state = none

noncomputable def steps (oracle : Oracle) (M : Machine n) (start : Fin n) : ℕ := by
  classical exact if h : Halts oracle M start then Nat.find h else 0

/-- The zero-state competition has value zero. A nonhalting table also contributes zero. -/
noncomputable def longest (oracle : Oracle) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Finset.univ.sup (fun M : Machine (n + 1) => steps oracle M 0)

theorem steps_le_longest (oracle : Oracle) (M : Machine (n + 1)) :
    steps oracle M 0 ≤ longest oracle (n + 1) :=
  Finset.le_sup (f := fun T : Machine (n + 1) => steps oracle T 0) (Finset.mem_univ M)

/-- Knowing the record gives a time limit for deciding whether any table of that size halts. -/
theorem halts_iff_bounded (oracle : Oracle) (M : Machine (n + 1)) :
    Halts oracle M 0 ↔ ∃ t ≤ longest oracle (n + 1), (run oracle M 0 t).state = none := by
  classical
  constructor
  · intro h
    exact ⟨Nat.find h, by simpa [steps, h] using steps_le_longest oracle M, Nat.find_spec h⟩
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩

def lift (M : Beaver.Machine n) : Machine n := fun q b => .inl (M q b)

theorem run_lift (oracle : Oracle) (M : Beaver.Machine n) (start : Fin n) (t : ℕ) :
    run oracle (lift M) start t = Beaver.run M start t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, ih, Beaver.run]
    generalize Beaver.run M start t = c
    cases c with
    | mk state l b r => cases state <;> rfl

/-! A program number pairs its number of active states minus one with its table.
Each state's row pairs the instructions for reading zero and one. We use computable
pairing throughout, so a machine can prepare another machine's code on the tape. -/

private def encodeState : Option (Fin n) → ℕ
  | none => 0
  | some q => q.val + 1

private def decodeState (n : ℕ) : ℕ → Option (Fin n)
  | 0 => none
  | q + 1 => if h : q < n then some ⟨q, h⟩ else none

private theorem decode_encode_state (q : Option (Fin n)) :
    decodeState n (encodeState q) = q := by
  cases q with
  | none => rfl
  | some q => simp [decodeState, encodeState, q.isLt]

private def encodeAction : Action n → ℕ
  | .inl (write, dir, next) =>
    Nat.pair 0 (Nat.pair write.toNat (Nat.pair dir.toNat (encodeState next)))
  | .inr (no, yes) => Nat.pair 1 (Nat.pair (encodeState no) (encodeState yes))

private def decodeAction (n code : ℕ) : Action n :=
  let (tag, data) := code.unpair
  let (a, b) := data.unpair
  if tag = 0 then
    .inl (a != 0, b.unpair.1 != 0, decodeState n b.unpair.2)
  else .inr (decodeState n a, decodeState n b)

private theorem decode_encode_action (a : Action n) : decodeAction n (encodeAction a) = a := by
  rcases a with ⟨write, dir, next⟩ | ⟨no, yes⟩
  · cases write <;> cases dir <;> simp [encodeAction, decodeAction, decode_encode_state]
  · simp [encodeAction, decodeAction, decode_encode_state]

private def packRows : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => Nat.pair (f 0) (packRows (fun i => f i.succ))

private def rowAt : ℕ → ℕ → ℕ
  | 0, table => table.unpair.1
  | i + 1, table => rowAt i table.unpair.2

private theorem rowAt_packRows (f : Fin n → ℕ) (i : Fin n) :
    rowAt i.val (packRows f) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [packRows, rowAt]
    · simpa [packRows, rowAt] using ih (fun k => f k.succ) j

def encodeTable (M : Machine n) : ℕ :=
  packRows (fun q => Nat.pair (encodeAction (M q false)) (encodeAction (M q true)))

def decodeTable (n table : ℕ) : Machine n := fun q bit =>
  let row := (rowAt q.val table).unpair
  decodeAction n (if bit then row.2 else row.1)

/-- Every finite transition table has a code that decodes back to it. -/
theorem decode_encode_table (M : Machine n) : decodeTable n (encodeTable M) = M := by
  funext q bit
  cases bit <;> simp [decodeTable, encodeTable, rowAt_packRows, decode_encode_action]

def codeHalts (oracle : Oracle) (code : ℕ) : Prop :=
  let (n, table) := code.unpair
  Halts oracle (decodeTable (n + 1) table) 0

/-- The halting set of blank-tape machines equipped with the given oracle. -/
noncomputable def jump (oracle : Oracle) (code : ℕ) : Bool := by
  classical exact decide (codeHalts oracle code)

theorem jump_encode (oracle : Oracle) (M : Machine (n + 1)) :
    jump oracle (Nat.pair n (encodeTable M)) = true ↔ Halts oracle M 0 := by
  classical
  rw [jump, decide_eq_true_eq]
  unfold codeHalts
  rw [Nat.unpair_pair]
  change Halts oracle (decodeTable (n + 1) (encodeTable M)) 0 ↔ _
  rw [decode_encode_table]

/-- Level zero is the computable oracle that always answers no. -/
noncomputable def finiteJump : ℕ → Oracle
  | 0 => fun _ => false
  | k + 1 => jump (finiteJump k)

/-- The effective join at ω. Pairing the level with the question selects its finite oracle. -/
noncomputable def omegaJump (query : ℕ) : Bool :=
  finiteJump query.unpair.1 query.unpair.2

theorem omegaJump_pair (level code : ℕ) :
    omegaJump (Nat.pair level code) = finiteJump level code := by simp [omegaJump]

end Googology.OracleBeaver
