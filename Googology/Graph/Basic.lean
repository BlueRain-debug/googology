import Mathlib.Data.ENat.Lattice

/-!
# 比較グラフの頂点と辺の型

頂点は 2 種類ある。

* 数 `Num = ℕ∞`。有限であること(`≠ ⊤`)は定義の一部ではなく、別の定理として示す。
  こうすると「悪い列の長さの上限」のような数を、有限性の証明を待たずに定義できる。
* 関数 `Fn = ℕ → ℕ∞`。数の族として扱う。

辺は、数どうしでは `≤`、`<`、`=` の 3 つ、関数どうしでは `Fn.LeFrom` と `Fn.LeAffine` の 2 つ。
関数の辺は閾値を明示するので、個々の引数での数の辺が機械的に出る。
-/

namespace Googology

/-- 数。 -/
abbrev Num := ℕ∞

/-- 関数。 -/
abbrev Fn := ℕ → ℕ∞

/-- 述語を満たす自然数の上限。満たす数に上界がなければ `⊤`。 -/
noncomputable def supOf (P : ℕ → Prop) : Num := ⨆ m, ⨆ (_ : P m), (m : ℕ∞)

theorem le_supOf {P : ℕ → Prop} {m : ℕ} (h : P m) : (m : ℕ∞) ≤ supOf P :=
  le_iSup₂ (f := fun m (_ : P m) => (m : ℕ∞)) m h

theorem supOf_le {P : ℕ → Prop} {b : ℕ∞} (h : ∀ m, P m → (m : ℕ∞) ≤ b) : supOf P ≤ b :=
  iSup₂_le h

/-- 述語を満たす最大の数が `m` なら、上限は `m`。 -/
theorem supOf_eq {P : ℕ → Prop} {m : ℕ} (hm : P m) (hmax : ∀ k, P k → k ≤ m) : supOf P = m :=
  le_antisymm (supOf_le fun k hk => by exact_mod_cast hmax k hk) (le_supOf hm)

/-- `N` 以降の各点で `f n ≤ g n`。 -/
def Fn.LeFrom (N : ℕ) (f g : Fn) : Prop := ∀ n, N ≤ n → f n ≤ g n

/-- `N` 以降で `f n ≤ g (a * n + b)`。引数のずれを許した比較。 -/
def Fn.LeAffine (N a b : ℕ) (f g : Fn) : Prop := ∀ n, N ≤ n → f n ≤ g (a * n + b)

theorem Fn.LeFrom.refl (f : Fn) : Fn.LeFrom 0 f f := fun _ _ => le_rfl

theorem Fn.LeFrom.trans {N M : ℕ} {f g h : Fn} (h₁ : Fn.LeFrom N f g) (h₂ : Fn.LeFrom M g h) :
    Fn.LeFrom (max N M) f h := fun n hn =>
  (h₁ n (le_trans (le_max_left _ _) hn)).trans (h₂ n (le_trans (le_max_right _ _) hn))

/-- 関数の辺から数の辺が出る。 -/
theorem Fn.LeFrom.apply {N k : ℕ} {f g : Fn} (h : Fn.LeFrom N f g) (hk : N ≤ k) : f k ≤ g k :=
  h k hk

theorem Fn.LeAffine.apply {N a b k : ℕ} {f g : Fn} (h : Fn.LeAffine N a b f g) (hk : N ≤ k) :
    f k ≤ g (a * k + b) :=
  h k hk

theorem Fn.LeFrom.toAffine {N : ℕ} {f g : Fn} (h : Fn.LeFrom N f g) : Fn.LeAffine N 1 0 f g :=
  fun n hn => by simpa using h n hn

end Googology
