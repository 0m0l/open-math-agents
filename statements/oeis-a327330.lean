import Mathlib

namespace OMA.S_oeis_a327330

/-- A row of the triangular grid. The bit at column x indicates whether
the vertex has been touched, or is a free end respectively. -/
structure Row where
  occupied : ℕ
  free : ℕ

structure Stage where
  rows : List Row
  total : ℕ

/-- Count the vertices represented by a bitset. -/
def countBits (x : ℕ) : ℕ := (Nat.digits 2 x).sum

def zeroRows (n : ℕ) : List Row := List.replicate n ⟨0, 0⟩
def zeroBits (n : ℕ) : List ℕ := List.replicate n 0

/-- Both shapes have two outgoing ends. In coordinates with horizontal
step one and vertical step two, I sends an end to (0, ±2) and V sends
ends to (±1, -1). Each placement grows the coordinate frame by one
column and two rows on each side, so it contains the entire structure. -/
def place (vertical : Bool) (s : Stage) : Stage :=
  let free := s.rows.map Row.free
  let rows := zeroRows 2 ++ s.rows ++ zeroRows 2
  let left := if vertical then
      free.map (· <<< 1) ++ zeroBits 4
    else
      zeroBits 1 ++ free ++ zeroBits 3
  let right := if vertical then
      zeroBits 4 ++ free.map (· <<< 1)
    else
      zeroBits 1 ++ free.map (· <<< 2) ++ zeroBits 3
  let emitted := List.zipWith Prod.mk left right
  let next := List.zipWith (fun row (a, b) =>
      let old := row.occupied <<< 1
      let single := a ^^^ b
      ⟨old ||| (a ||| b), single ^^^ (single &&& old)⟩) rows emitted
  ⟨next, s.total + (free.map countBits).sum⟩

/-- The sole seed vertex is where the first pick is placed. With
`startsVertical = true` the count is A327330, otherwise A327332. -/
def run (startsVertical : Bool) : ℕ → Stage
  | 0 => ⟨[⟨1, 1⟩], 0⟩
  | n + 1 => place (if n % 2 = 0 then startsVertical else !startsVertical)
      (run startsVertical n)

def term (startsVertical : Bool) (n : ℕ) : ℕ := (run startsVertical n).total

/-- The two toothpick structures are conjectured to have equal total counts
after every power-of-two stage. -/
theorem main : ∀ k : ℕ, term true (2 ^ k) = term false (2 ^ k) := by
  sorry

end OMA.S_oeis_a327330
