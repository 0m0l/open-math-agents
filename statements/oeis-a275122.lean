import Mathlib.Data.Fintype.Card

/-!
# A275122: Pascal's hexagonal pyramid, read by slices, with each slice read by rows.

Source: https://oeis.org/A275122
Credit: @agi2029

Odd terms in layer x, where x is 1 less than a power of 2, form a hexaflake (conjectured).
Aresh Pourkavoos, July 18, 2016.

Conventions:
- Layer 0 is a single 1 at the origin. The flattened sequence has offset 1.
- The coordinate axes meet at 120 degrees. The seven offsets are the center and its six neighbors.
- Hexaflake means a finite stage of the seven-copy, one-third-scale construction linked
  in the entry. An odd cell represents one retained tile. An exact match means a
  bijection of tile centers preserving squared distances up to a common positive scale.
  A ratio of positive integers suffices because all squared distances are integers.
  The conjecture allows any finite hexaflake depth for each selected layer.
- Integer recurrence reproduced all 10648 terms in the OEIS b-file.
-/

namespace OMA.S_oeis_a275122

/-- The center and the six adjacent cells in oblique coordinates. -/
def offsets : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 0), (0, -1), (-1, -1)]

/-- Layer entries of the hexagonal Pascal pyramid, extended by zero. -/
def entry : ℕ → (ℤ × ℤ) → ℕ
  | 0, p => if p = (0, 0) then 1 else 0
  | n + 1, p =>
      (offsets.map fun d => entry n (p.1 - d.1, p.2 - d.2)).sum

/-- The odd entries, listed by their cell centers. -/
def oddCells (n : ℕ) : List (ℤ × ℤ) :=
  let coordinates := (List.range (2 * n + 1)).map fun i => (i : ℤ) - n
  ((coordinates.flatMap fun x => coordinates.map fun y => (x, y)).filter
    fun p => entry n p % 2 == 1)

/-- A stage center indexed by a word of base-seven copy choices. At each stage the
previous centers are dilated by three and each is replaced with seven centers. -/
def hexaflakeCenter : ℕ → ℕ → (ℤ × ℤ)
  | 0, _ => (0, 0)
  | depth + 1, i =>
      let parent := hexaflakeCenter depth (i / 7)
      let offset := (offsets[i % 7]?).getD (0, 0)
      (3 * parent.1 + offset.1, 3 * parent.2 + offset.2)

/-- Squared Euclidean distance in the 120 degree coordinate basis. -/
def distanceSquared (p q : ℤ × ℤ) : ℤ :=
  let x := p.1 - q.1
  let y := p.2 - q.2
  x ^ 2 + y ^ 2 - x * y

/-- The centers form a finite hexaflake stage up to Euclidean similarity. -/
def formsHexaflake (cells : List (ℤ × ℤ)) : Prop :=
  ∃ (depth : ℕ) (matchCells : Fin cells.length ≃ Fin (7 ^ depth))
      (numerator denominator : ℤ),
    0 < numerator ∧ 0 < denominator ∧ ∀ i j : Fin cells.length,
      denominator * distanceSquared (cells.get i) (cells.get j) =
        numerator * distanceSquared (hexaflakeCenter depth (matchCells i).val)
          (hexaflakeCenter depth (matchCells j).val)

/-- Every layer one less than a power of two is conjectured to form a hexaflake. -/
theorem main : ∀ k : ℕ, formsHexaflake (oddCells (2 ^ k - 1)) := by
  sorry

end OMA.S_oeis_a275122
