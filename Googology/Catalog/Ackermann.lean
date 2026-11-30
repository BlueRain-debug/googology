import Googology.Catalog.BowersArrays
import Mathlib.Computability.Ackermann

/-!
# Ackermann functions and numbers

Ackermann–Péter recursion and Conway and Guy's diagonal of Knuth arrows give two different
sequences. The arrow diagonal recovers several of Bowers's named three-entry arrays exactly.
-/

namespace Googology

/-- The diagonal A(n,n) of the Ackermann–Péter function, with A(0,n) = n+1.
A(m+1,0) = A(m,1), and A(m+1,n+1) = A(m,A(m+1,n)). This is the Péter–Robinson convention
formalized as ack in Mathlib; see Rózsa Péter, *Rekursive Funktionen* (1951). -/
@[googol_node "Ackermann A({},{})"]
noncomputable def ackermann : Fn := fun n => (ack n n : ℕ)

/-- Conway and Guy's nth Ackermann number has n arrows between two copies of n, for n ≥ 1.
At 0 the library's zero-arrow convention gives 0. See *The Book of Numbers* (1996), p. 60. -/
@[googol_node "Ackermann number {}"]
noncomputable def ackermannNumber : Fn := fun n => (arrow n n n : ℕ)

@[googol_edge] theorem ackermann_finite : Fn.AllFinite ackermann := fun _ => ENat.natCast_ne_top _
@[googol_edge] theorem ackermannNumber_finite : Fn.AllFinite ackermannNumber :=
  fun _ => ENat.natCast_ne_top _

@[googol_edge] theorem ackermann_strictMono : StrictMono ackermann := by
  intro x y h
  exact Nat.cast_lt.mpr ((ack_strictMono_right x h).trans_le (ack_mono_left y h.le))

@[googol_edge] theorem ackermann_three : ackermann 3 = 61 := by
  change ((ack 3 3 : ℕ) : ℕ∞) = 61
  rw [ack_three]
  norm_num

@[googol_edge] theorem ackermannNumber_three : ackermannNumber 3 = tritri := rfl
@[googol_edge] theorem ackermannNumber_four : ackermannNumber 4 = tritet := rfl
@[googol_edge] theorem ackermannNumber_five : ackermannNumber 5 = tripent := rfl
@[googol_edge] theorem ackermannNumber_seven : ackermannNumber 7 = trisept := rfl
@[googol_edge] theorem ackermannNumber_ten : ackermannNumber 10 = tridecal := rfl

end Googology
