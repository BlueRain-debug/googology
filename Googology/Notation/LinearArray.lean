import Googology.Notation.ArrowTen
import Mathlib.Data.List.Shortlex
import Mathlib.Logic.Function.Iterate

/-!
# Bowers's linear arrays

This is the exponentiation convention of *Infinity Scrapers*. The rules for a linear array
are also given in Chris Bird's *Linear Array Notation*, p. 1. With more than three entries,
find the first entry after the prime (second entry) that exceeds one. Lower that entry by one,
put the previous value immediately before it, and fill the intervening places with the base.
The previous value uses the same array with the prime reduced by one.
-/

namespace Googology.LinearArray

-- Controls count from one in print. Storing each one less makes a run of ones a run of zeros.
private inductive Pivot : List ℕ → Type where
  | none (k : ℕ) : Pivot (List.replicate k 0)
  | found (k rank : ℕ) (rest : List ℕ) : Pivot (List.replicate k 0 ++ (rank + 1) :: rest)

private def pivot : (cs : List ℕ) → Pivot cs
  | [] => .none 0
  | (n + 1) :: cs => .found 0 n cs
  | 0 :: cs => match pivot cs with
    | .none k => .none (k + 1)
    | .found k n rest => .found (k + 1) n rest

-- Later controls take precedence. Lowering the pivot outweighs every replacement on its left.
private def Below (xs ys : List ℕ) : Prop := List.Shortlex (· < ·) xs.reverse ys.reverse

private theorem below_pivot (low high : List ℕ) (n : ℕ) (rest : List ℕ)
    (len : low.length = high.length) :
    Below (low ++ n :: rest) (high ++ (n + 1) :: rest) := by
  simp only [Below, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
  apply List.Shortlex.append_left
  exact List.Shortlex.of_lex (by simp [len]) (.rel (by omega))

private theorem wf : WellFounded Below :=
  InvImage.wf List.reverse (List.Shortlex.wf Nat.lt_wfRel.wf)

/-- Each recursive call lowers a control. Iterating the resulting step accounts for the prime:
at prime one the value is the base and each successor uses the preceding value once. -/
private def rowStep (a : ℕ) : {cs : List ℕ} → Pivot cs →
    ((ys : List ℕ) → Below ys cs → ℕ → ℕ) → ℕ → ℕ
  | _, .none _, _ => fun b => a ^ b
  | _, .found 0 n rest, rec => fun b =>
    (rec (n :: rest) (below_pivot [] [] n rest rfl))^[b - 1] a
  | _, .found (k + 1) n rest, rec => fun b =>
    (fun x => rec (List.replicate k (a - 1) ++ (x - 1) :: n :: rest)
      (by simpa only [List.append_assoc, List.singleton_append] using
        below_pivot (List.replicate k (a - 1) ++ [x - 1]) (List.replicate (k + 1) 0) n rest (by simp)) a)^[b - 1] a

-- Strip trailing unit controls, and use the existing arrow definition for the three-entry rule.
private def evalRow (a : ℕ) (cs : List ℕ) (rec : ∀ ys, Below ys cs → ℕ → ℕ) : ℕ → ℕ :=
  match cs with
  | [] => fun b => a ^ b
  | [c] => arrow a (c + 1)
  | c :: d :: tail =>
    let entries := c :: d :: tail
    if entries.getLast? = some 0 then
      rec entries.dropLast (List.Shortlex.of_length_lt (by simp [entries, List.length_dropLast]))
    else rowStep a (pivot entries) rec

private noncomputable def row (a : ℕ) : List ℕ → ℕ → ℕ := wf.fix (evalRow a)

private theorem row_eq (a : ℕ) (cs : List ℕ) :
    row a cs = evalRow a cs (fun ys _ => row a ys) := WellFounded.fix_eq ..

/-- The array {a, b, c₁, …, cₖ}, with positive entries in the original notation. -/
noncomputable def value (a b : ℕ) (controls : List ℕ) : ℕ :=
  row a (controls.map (· - 1)) b

/-- Three entries recover Knuth's arrows, with the third entry counting the arrows. -/
theorem three_entries (a b c : ℕ) : value a b [c + 1] = arrow a (c + 1) b := by
  unfold value
  simp only [List.map_cons, List.map_nil, Nat.add_one_sub_one]
  rw [row_eq]
  rfl

/-- At {a, b, 1, 2}, the previous value becomes the arrow count between a and a. -/
theorem one_two (a b : ℕ) (ha : 0 < a) :
    value a b [1, 2] = (fun n => arrow a n a)^[b - 1] a := by
  unfold value
  rw [row_eq]
  change (fun n => row a [n - 1, 0] a)^[b - 1] a = _
  generalize b - 1 = m
  have pos : ∀ k t, 0 < arrow a (k + 1) t := by
    intro k
    induction k with
    | zero => intro t; rw [arrow_one]; positivity
    | succ k ih =>
      intro t
      cases t with
      | zero => simp [arrow]
      | succ t => rw [arrow_succ_succ]; exact ih _
  suffices both : (fun n => row a [n - 1, 0] a)^[m] a = (fun n => arrow a n a)^[m] a ∧
      0 < (fun n => arrow a n a)^[m] a from both.1
  induction m with
  | zero => exact ⟨rfl, ha⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero ih.2.ne'
    simp only [hn, Nat.add_one_sub_one]
    constructor
    · rw [row_eq]
      change row a [n] a = arrow a (n + 1) a
      rw [row_eq]
      rfl
    · exact pos _ _

/-- Increasing the third control of a four-entry array iterates the preceding row. -/
theorem four_succ (a b c : ℕ) :
    value a b [c + 2, 2] = (fun x => value a x [c + 1, 2])^[b - 1] a := by
  unfold value
  rw [row_eq]
  rfl

/-- A five-entry example of the pivot rule with two intervening ones. At prime two the previous
value is a, so the filled prefix consists of four copies of a. The trailing one drops out. -/
theorem five_entry_reset (a : ℕ) : value a 2 [1, 1, 2] = value a a [a, a] := by
  unfold value
  rw [row_eq]
  change row a [a - 1, a - 1, 0] a = row a [a - 1, a - 1] a
  rw [row_eq a [a - 1, a - 1, 0]]
  rfl

end Googology.LinearArray
