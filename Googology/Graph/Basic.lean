import Mathlib.Data.ENat.Lattice

/-!
# The types of nodes and edges of the comparison graph

There are two kinds of nodes.

* Numbers, `Num = ℕ∞`. Being finite (`≠ ⊤`) is not part of the definition; it is a separate theorem.
  This lets a number such as "the supremum of the lengths of bad sequences" be defined before its
  finiteness is proved.
* Functions, `Fn = ℕ → ℕ∞`, treated as families of numbers.

Edges between numbers are `≤`, `<` and `=`. The function bounds `Fn.LeFrom` and `Fn.LeAffine`
give a threshold for deriving number edges. `Fn.EventuallyLT` records strict growth when the
statement only guarantees that a threshold exists.
-/

namespace Googology

/-- A number. -/
abbrev Num := ℕ∞

/-- A function. -/
abbrev Fn := ℕ → ℕ∞

/-- Every value of the function is finite. -/
def Fn.AllFinite (f : Fn) : Prop := ∀ n, f n ≠ ⊤

/-- The supremum of the natural numbers satisfying a predicate; `⊤` if they are unbounded. -/
noncomputable def supOf (P : ℕ → Prop) : Num := ⨆ m, ⨆ (_ : P m), (m : ℕ∞)

theorem le_supOf {P : ℕ → Prop} {m : ℕ} (h : P m) : (m : ℕ∞) ≤ supOf P :=
  le_iSup₂ (f := fun m (_ : P m) => (m : ℕ∞)) m h

theorem supOf_le {P : ℕ → Prop} {b : ℕ∞} (h : ∀ m, P m → (m : ℕ∞) ≤ b) : supOf P ≤ b :=
  iSup₂_le h

/-- If `m` is the largest number satisfying the predicate, the supremum is `m`. -/
theorem supOf_eq {P : ℕ → Prop} {m : ℕ} (hm : P m) (hmax : ∀ k, P k → k ≤ m) : supOf P = m :=
  le_antisymm (supOf_le fun k hk => by exact_mod_cast hmax k hk) (le_supOf hm)

/-- `f n ≤ g n` at every `n ≥ N`. -/
def Fn.LeFrom (N : ℕ) (f g : Fn) : Prop := ∀ n, N ≤ n → f n ≤ g n

/-- `f n ≤ g (a * n + b)` at every `n ≥ N`: a comparison that allows a shift of the argument. -/
def Fn.LeAffine (N a b : ℕ) (f g : Fn) : Prop := ∀ n, N ≤ n → f n ≤ g (a * n + b)

/-- Beyond some threshold, every value of f is strictly below the corresponding value of g. -/
def Fn.EventuallyLT (f g : Fn) : Prop := ∃ N, ∀ n ≥ N, f n < g n

theorem Fn.LeFrom.refl (f : Fn) : Fn.LeFrom 0 f f := fun _ _ => le_rfl

theorem Fn.LeFrom.trans {N M : ℕ} {f g h : Fn} (h₁ : Fn.LeFrom N f g) (h₂ : Fn.LeFrom M g h) :
    Fn.LeFrom (max N M) f h := fun n hn =>
  (h₁ n (le_trans (le_max_left _ _) hn)).trans (h₂ n (le_trans (le_max_right _ _) hn))

/-- A function edge gives a number edge. -/
theorem Fn.LeFrom.apply {N k : ℕ} {f g : Fn} (h : Fn.LeFrom N f g) (hk : N ≤ k) : f k ≤ g k :=
  h k hk

theorem Fn.LeAffine.apply {N a b k : ℕ} {f g : Fn} (h : Fn.LeAffine N a b f g) (hk : N ≤ k) :
    f k ≤ g (a * k + b) :=
  h k hk

theorem Fn.LeFrom.toAffine {N : ℕ} {f g : Fn} (h : Fn.LeFrom N f g) : Fn.LeAffine N 1 0 f g :=
  fun n hn => by simpa using h n hn

end Googology
