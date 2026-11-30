import Mathlib.Data.Nat.Log
import Mathlib.Logic.Function.Iterate

/-! # Hereditary base change and the finite blocks of the Löb–Wainer hierarchy -/

namespace Googology.Goodstein

/-- Change the base in a hereditary normal form. If n = d·b^k + r with k maximal,
the digit d stays constant, while both k and r undergo hereditary base change. -/
def rebase (b c n : ℕ) (hb : 2 ≤ b) : ℕ :=
  if _hn : n = 0 then 0 else
    let k := Nat.log b n
    let power := b ^ k
    n / power * c ^ rebase b c k hb + rebase b c (n % power) hb
termination_by n
decreasing_by
  · exact Nat.log_lt_self _ _hn
  · exact (Nat.mod_lt _ (Nat.pow_pos (by omega))).trans_le (Nat.pow_log_le_self _ _hn)

/-- At step t the base is t + 2. Natural subtraction keeps zero fixed. -/
def term (start : ℕ) : ℕ → ℕ
  | 0 => start
  | t + 1 => rebase (t + 2) (t + 3) (term start t) (by omega) - 1

end Googology.Goodstein

namespace Googology.Wainer

/-- r successor levels above a given function, with n iterations at argument n. -/
def rise (base : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => base
  | r + 1 => fun n => (rise base r)^[n] n

/-- Level ω·q. The fundamental sequence for ω·(q+1) has nth term ω·q+n. -/
def block : ℕ → ℕ → ℕ
  | 0 => Nat.succ
  | q + 1 => fun n => rise (block q) n n

private theorem le_iterate {f : ℕ → ℕ} (hf : ∀ x, x ≤ f x) (k n : ℕ) : n ≤ f^[k] n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hf _)

theorem le_rise {f : ℕ → ℕ} (hf : ∀ x, x ≤ f x) (r n : ℕ) : n ≤ rise f r n := by
  induction r generalizing n with
  | zero => exact hf n
  | succ r ih => exact le_iterate ih n n

theorem le_block (q n : ℕ) : n ≤ block q n := by
  induction q generalizing n with
  | zero => exact Nat.le_succ n
  | succ q ih => exact le_rise ih n n

theorem le_first_successor (n : ℕ) (hn : 1 ≤ n) : block 1 n ≤ rise (block 1) 1 n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change block 1 (k + 1) ≤ (block 1)^[k + 1] (k + 1)
  rw [Function.iterate_succ_apply]
  exact le_iterate (le_block 1) _ _

end Googology.Wainer
