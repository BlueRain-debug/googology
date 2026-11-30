import Mathlib.Logic.Function.Iterate

/-!
# Fish's transformations

These recurrences follow Fish's *巨大数論*, §4.4, including the book's versions of F₂ and F₃.
An iterate may act on a number, a function, or an entire state, according to its type.
-/

namespace Googology.Fish

abbrev NatFn := ℕ → ℕ
abbrev Transform := NatFn → NatFn

/-- Ackermann recursion starting with an arbitrary first row f. -/
def rows (f : NatFn) : ℕ → ℕ → ℕ
  | 0, n => f n
  | m + 1, 0 => rows f m 1
  | m + 1, n + 1 => rows f m (rows f (m + 1) n)

def diagonal (f : NatFn) (x : ℕ) : ℕ := rows f x x

abbrev Pair := ℕ × NatFn

def step (p : Pair) : Pair := (diagonal p.2 p.1, diagonal p.2)

def next₁ (state : Pair × (Pair → Pair)) : Pair × (Pair → Pair) :=
  let (p, s) := state
  let t := s^[p.2 p.1]
  (t p, t)

/-- The star of a transformation T applies T x times to f before evaluating at x. -/
def star (t : Transform) (f : NatFn) (x : ℕ) : ℕ := (t^[x] f) x

def next₂ (state : Pair × Transform) : Pair × Transform :=
  let ((m, f), s) := state
  let t := s^[f m]
  (((t f) m, star t f), t)

/-- Fish's s(n) for n ≥ 1, with n − 1 in the index. -/
def sRow : ℕ → Transform
  | 0 => fun f x => f^[x] x
  | n + 1 => star (sRow n)

/-- Fish's ss(1); its star is ss(2). Only positive inputs occur in the definition of F₃. -/
def ssOne (f : NatFn) (x : ℕ) : ℕ := sRow (x - 1) f x

end Googology.Fish
