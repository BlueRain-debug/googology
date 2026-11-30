import Mathlib.Logic.Function.Iterate

/-!
# 多角形表記(Steinhaus–Moser 表記)

三角形の中の `n` は `n ^ n`。`k + 1` 角形の中の `n` は、`n` を `k` 角形で `n` 重に囲んだ数。
-/

namespace Googology

/-- `polygon k n` は、`n` を `k + 3` 角形で囲んだ数。 -/
def polygon : ℕ → ℕ → ℕ
  | 0, n => n ^ n
  | k + 1, n => (polygon k)^[n] n

end Googology
