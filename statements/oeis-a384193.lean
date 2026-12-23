import Mathlib.Data.Nat.Basic

/-!
# OEIS A384193: spatial periodicity in the rule-210 triangular automaton

Sources:
* https://lefttosolve.com/p/oeis-a384193
* https://oeis.org/A384193

The OEIS comment reports approximate spatial repetition in the picture of
`a(65534)` and asks for exact periodicity later in the sequence. We interpret
this as two consecutive copies in a later row and test the least period of
the repeated band. The source leaves the band's position and width open.

Credit: Paul Cousin, OEIS A384193.
-/

namespace OMA.S_oeis_a384193

/-- An upward triangle `(x,y)` shares edges with the downward triangles at
`(x,y), (x-1,y), (x,y-1)`; the reverse incidences determine the other cases. -/
inductive Orientation where
  | up | down
  deriving DecidableEq

private def bit (b : Bool) : Nat := if b then 1 else 0

/-- Rule 210 flips a cell exactly when one of its three neighbors is on. -/
def rule210 (self a b c : Bool) : Bool :=
  if bit a + bit b + bit c = 1 then !self else self

/-- Initial condition: just the upward triangle at the origin is on. -/
def cell : Nat → Orientation → Int → Int → Bool
  | 0, .up, x, y => (x == 0) && (y == 0)
  | 0, .down, _, _ => false
  | t + 1, .up, x, y =>
    rule210 (cell t .up x y) (cell t .down x y)
      (cell t .down (x - 1) y) (cell t .down x (y - 1))
  | t + 1, .down, x, y =>
    rule210 (cell t .down x y) (cell t .up x y)
      (cell t .up (x + 1) y) (cell t .up x (y + 1))

/-- One ray parallel to a side of the origin triangle. Offset zero is the
origin and gives the least significant bit of the OEIS integer. -/
def sliceBit (t i : Nat) : Bool :=
  cell t (if i % 2 = 0 then .up else .down) (Int.ofNat (i / 2)) 0

/-- Encode the first `t+1` cells. Each update can propagate at most one edge. -/
def a (t : Nat) : Nat :=
  (List.range (t + 1)).foldl
    (fun acc i => if sliceBit t i then acc + 2 ^ i else acc) 0

/-- Two adjacent copies in the time-`t` slice, with no shorter period.
The cyclic comparison excludes a longer block obtained by grouping
copies of a shorter one. -/
def repeatedBand (t start period : Nat) : Prop :=
  0 < period ∧ start + 2 * period ≤ t + 1 ∧
    (∀ i : Nat, i < period →
      sliceBit t (start + period + i) = sliceBit t (start + i)) ∧
    ∀ shift : Nat, 0 < shift → shift < period →
      ∃ i : Nat, i < period ∧
        sliceBit t (start + (i + shift) % period) ≠ sliceBit t (start + i)

/-- A row after the illustrated example contains an exact repeated band
whose least period is a positive multiple of 12288. -/
def spatialPeriodicityConjecture : Prop :=
  ∃ t start period : Nat, 65534 < t ∧ 12288 ∣ period ∧ repeatedBand t start period

/-- The OEIS conjecture, stated as a proposition. -/
theorem main : spatialPeriodicityConjecture := by
  sorry

end OMA.S_oeis_a384193
