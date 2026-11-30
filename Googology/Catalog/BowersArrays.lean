import Googology.Catalog.Bowers
import Googology.Notation.LinearArray

/-!
# Bowers's named arrays

The three-entry names use Knuth's arrows. The longer rows use the linear array rules in
Jonathan Bowers's *Infinity Scrapers* and Chris Bird's *Linear Array Notation*. A fourth
entry can already carry a number past Graham's. In a goobol the row has one hundred entries.
-/

namespace Googology

/-- Giggolplex is `10↑↑giggol`. A tower of tens whose height is itself a tower of one hundred tens.
Jonathan Bowers, *Infinity Scrapers*. -/
@[googol_node "Giggolplex"]
noncomputable def giggolplex : Num := (arrow 10 2 giggol.toNat : ℕ)

/-- Gaggol is `10↑↑↑100`. Pentation takes the place of the tetration used in the giggol. Jonathan
Bowers, *Infinity Scrapers*. -/
@[googol_node "Gaggol"]
noncomputable def gaggol : Num := (arrow 10 3 100 : ℕ)

/-- Tritet is `4↑⁴4`. The three entries of its array are all four. Jonathan Bowers, *Infinity
Scrapers*. -/
@[googol_node "Tritet"]
noncomputable def tritet : Num := (arrow 4 4 4 : ℕ)

/-- Tripent is `5↑⁵5`. Five arrows separate two fives. Jonathan Bowers, *Infinity Scrapers*. -/
@[googol_node "Tripent"]
noncomputable def tripent : Num := (arrow 5 5 5 : ℕ)

/-- Trisept is `7↑⁷7`. Seven arrows separate two sevens. Jonathan Bowers, *Infinity Scrapers*. -/
@[googol_node "Trisept"]
noncomputable def trisept : Num := (arrow 7 7 7 : ℕ)

/-- Geegol is `10↑⁴100`. The rank rises to four while the right argument stays at one hundred.
Jonathan Bowers, *Infinity Scrapers*. -/
@[googol_node "Geegol"]
noncomputable def geegol : Num := (arrow 10 4 100 : ℕ)

/-- Gigol is `10↑⁵100`. The single g in the middle distinguishes this rank-five number from the
giggol. Jonathan Bowers, *Infinity Scrapers*. -/
@[googol_node "Gigol"]
noncomputable def gigol : Num := (arrow 10 5 100 : ℕ)

/-- Goggol is `10↑⁶100`. Six arrows separate ten and one hundred. Jonathan Bowers, *Infinity
Scrapers*. -/
@[googol_node "Goggol"]
noncomputable def goggol : Num := (arrow 10 6 100 : ℕ)

/-- Gagol is `10↑⁷100`. The single g in the middle distinguishes it from the rank-three gaggol.
Jonathan Bowers, *Infinity Scrapers*. -/
@[googol_node "Gagol"]
noncomputable def gagol : Num := (arrow 10 7 100 : ℕ)

/-- Boogol is `10↑¹⁰⁰10`. A hundred is the number of arrows between the tens. Jonathan Bowers,
*Infinity Scrapers*. -/
@[googol_node "Boogol"]
noncomputable def boogol : Num := (arrow 10 100 10 : ℕ)

/-- Boogolplex is `10 ↑^boogol 10`. The boogol itself becomes the number of arrows. Jonathan Bowers,
*Infinity Scrapers*. -/
@[googol_node "Boogolplex"]
noncomputable def boogolplex : Num := (arrow 10 boogol.toNat 10 : ℕ)

/-- Corporol is `{10, 100, 1, 2}`. Start at ten and replace the current value by ten and ten with
that many arrows between them, 99 times. Jonathan Bowers, *Infinity Scrapers*. -/
@[googol_node "Corporol"]
noncomputable def corporol : Num := (LinearArray.value 10 100 [1, 2] : ℕ)

/-- Biggol is `{10, 10, 100, 2}`. The fourth entry calls for a new level of iteration beyond
three-entry arrays. Jonathan Bowers, *Infinity Scrapers*. -/
@[googol_node "Biggol"]
noncomputable def biggol : Num := (LinearArray.value 10 10 [100, 2] : ℕ)

/-- Tetratri is `{3, 3, 3, 3}`. Bowers uses the rules for linear arrays here. Conway assigns another
value to his chain of four threes. Jonathan Bowers, *Infinity Scrapers*. -/
@[googol_node "Tetratri"]
noncomputable def tetratri : Num := (LinearArray.value 3 3 [3, 3] : ℕ)

/-- Baggol is `{10, 10, 100, 3}`. Its third and fourth entries are one hundred and three. Jonathan
Bowers, *Infinity Scrapers*. -/
@[googol_node "Baggol"]
noncomputable def baggol : Num := (LinearArray.value 10 10 [100, 3] : ℕ)

/-- Supertet is `{4, 4, 4, 4}`. Four fours occupy a single row. Jonathan Bowers, *Infinity
Scrapers*. -/
@[googol_node "Supertet"]
noncomputable def supertet : Num := (LinearArray.value 4 4 [4, 4] : ℕ)

/-- Beegol is `{10, 10, 100, 4}`. The fourth entry is four in this member of the Baggol group.
Jonathan Bowers, *Infinity Scrapers*. -/
@[googol_node "Beegol"]
noncomputable def beegol : Num := (LinearArray.value 10 10 [100, 4] : ℕ)

/-- General (Tetradecal) is `{10, 10, 10, 10}`. Bowers gives the same four tens the names general
and tetradecal. Jonathan Bowers, *Infinity Scrapers*. -/
@[googol_node "General (Tetradecal)"]
noncomputable def tetradecal : Num := (LinearArray.value 10 10 [10, 10] : ℕ)

/-- Troogol is `{10, 10, 10, 100}`. Chris Bird named this four-entry array ending in one hundred.
Jonathan Bowers, *Infinity Scrapers*. -/
@[googol_node "Troogol"]
noncomputable def troogol : Num := (LinearArray.value 10 10 [10, 100] : ℕ)

/-- Triggol is `{10, 10, 10, 100, 2}`. A fifth entry controls the growth of the preceding four.
Jonathan Bowers, *Infinity Scrapers*. -/
@[googol_node "Triggol"]
noncomputable def triggol : Num := (LinearArray.value 10 10 [10, 100, 2] : ℕ)

/-- Pentatri is `{3, 3, 3, 3, 3}`. All five entries are three. Jonathan Bowers, *Infinity Scrapers*.
-/
@[googol_node "Pentatri"]
noncomputable def pentatri : Num := (LinearArray.value 3 3 [3, 3, 3] : ℕ)

/-- Traggol is `{10, 10, 10, 100, 3}`. One hundred is the fourth entry and three is the fifth.
Jonathan Bowers, *Infinity Scrapers*. -/
@[googol_node "Traggol"]
noncomputable def traggol : Num := (LinearArray.value 10 10 [10, 100, 3] : ℕ)

/-- Treegol is `{10, 10, 10, 100, 4}`. This name belongs to the Pentadecal group of linear arrays.
Jonathan Bowers, *Infinity Scrapers*. -/
@[googol_node "Treegol"]
noncomputable def treegol : Num := (LinearArray.value 10 10 [10, 100, 4] : ℕ)

/-- Superpent is `{5, 5, 5, 5, 5}`. All five entries are five. Jonathan Bowers, *Infinity Scrapers*.
-/
@[googol_node "Superpent"]
noncomputable def superpent : Num := (LinearArray.value 5 5 [5, 5, 5] : ℕ)

/-- Pentadecal is `{10, 10, 10, 10, 10}`. A single row of five tens. Jonathan Bowers, *Infinity
Scrapers*. -/
@[googol_node "Pentadecal"]
noncomputable def pentadecal : Num := (LinearArray.value 10 10 [10, 10, 10] : ℕ)

/-- Quadroogol is `{10, 10, 10, 10, 100}`. One hundred occupies the fifth position. Jonathan Bowers,
*Infinity Scrapers*. -/
@[googol_node "Quadroogol"]
noncomputable def quadroogol : Num := (LinearArray.value 10 10 [10, 10, 100] : ℕ)

/-- Hexatri is `{3, 3, 3, 3, 3, 3}`. Six threes occupy a single row. Chris Bird, *Bowers’ Named
Numbers*, p. 1. -/
@[googol_node "Hexatri"]
noncomputable def hexatri : Num := (LinearArray.value 3 3 [3, 3, 3, 3] : ℕ)

/-- Hexadecal is `{10, 10, 10, 10, 10, 10}`. Six tens occupy a single row. Chris Bird, *Bowers’
Named Numbers*, p. 1. -/
@[googol_node "Hexadecal"]
noncomputable def hexadecal : Num := (LinearArray.value 10 10 [10, 10, 10, 10] : ℕ)

/-- Quintoogol is `{10, 10, 10, 10, 10, 100}`. Five tens are followed by one hundred. Chris Bird,
*Bowers’ Named Numbers*, p. 1. -/
@[googol_node "Quintoogol"]
noncomputable def quintoogol : Num := (LinearArray.value 10 10 [10, 10, 10, 100] : ℕ)

/-- Iteral is an array of ten tens. The first two tens give the base and prime. Eight more tens
control the recursion. Jonathan Bowers, *Infinity Scrapers*. -/
@[googol_node "Iteral"]
noncomputable def iteral : Num := (LinearArray.value 10 10 (List.replicate 8 10) : ℕ)

/-- Goobol is an array of one hundred tens. Its array has one hundred entries altogether, compared
with ten for the iteral. Jonathan Bowers, *Infinity Scrapers*. -/
@[googol_node "Goobol"]
noncomputable def goobol : Num := (LinearArray.value 10 10 (List.replicate 98 10) : ℕ)

/-- Dupertri is an array of tritri threes. Tritri determines the length of the whole row of threes.
Jonathan Bowers, *Infinity Scrapers*. -/
@[googol_node "Dupertri"]
noncomputable def dupertri : Num := (LinearArray.value 3 3 (List.replicate (tritri.toNat - 2) 3) : ℕ)

/-- Goobolplex is an array of goobol tens. Even writing out the array would take a goobol entries.
Jonathan Bowers, *Infinity Scrapers*. -/
@[googol_node "Goobolplex"]
noncomputable def goobolplex : Num := (LinearArray.value 10 10 (List.replicate (goobol.toNat - 2) 10) : ℕ)

/-! Each named array is a natural number by the terminating recursion in the notation. -/

@[googol_edge] theorem giggolplex_finite : giggolplex ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem gaggol_finite : gaggol ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem tritet_finite : tritet ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem tripent_finite : tripent ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem trisept_finite : trisept ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem geegol_finite : geegol ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem gigol_finite : gigol ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem goggol_finite : goggol ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem gagol_finite : gagol ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem boogol_finite : boogol ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem boogolplex_finite : boogolplex ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem corporol_finite : corporol ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem biggol_finite : biggol ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem tetratri_finite : tetratri ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem baggol_finite : baggol ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem supertet_finite : supertet ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem beegol_finite : beegol ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem tetradecal_finite : tetradecal ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem troogol_finite : troogol ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem triggol_finite : triggol ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem pentatri_finite : pentatri ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem traggol_finite : traggol ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem treegol_finite : treegol ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem superpent_finite : superpent ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem pentadecal_finite : pentadecal ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem quadroogol_finite : quadroogol ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem hexatri_finite : hexatri ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem hexadecal_finite : hexadecal ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem quintoogol_finite : quintoogol ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem iteral_finite : iteral ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem goobol_finite : goobol ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem dupertri_finite : dupertri ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem goobolplex_finite : goobolplex ≠ ⊤ := ENat.natCast_ne_top _

end Googology
