import Mathlib

/-!
# A270072: new prime factors in an infinite-strip Game of Life pattern

Source: https://oeis.org/A270072 (definition and conjecture).
Credit: @ThomasMWWalker

Initially four adjacent rows are alive, each extending infinitely in both
horizontal directions. Every generation remains constant along each row.
An alive cell has two neighbors in its own row and three in each alive adjacent
row; a dead cell has only the latter neighbors. Thus the Life birth/survival
rule is exactly that one of the three consecutive rows is alive.

The finite profile grows by one row on each side at every step, with all rows
outside it dead. The profile is palindromic and has live endpoints, so its
base-two encoding is independent of which endpoint is read first.

This defines the sequence by the stated evolution, not by its printed decimal
table. It reproduces the six binary examples. Direct simulation disagrees with
the displayed decimal terms at indices 17, 21, 25, 26 and 27; these appear to be
transcription errors. In particular the evolution gives a(17) = 143881404513.
-/

namespace OMA.S_oeis_a270072

/-- One Life generation for a finite profile of horizontally constant rows. -/
def step (rows : List Bool) : List Bool :=
  let padded := [false, false] ++ rows ++ [false, false]
  (List.range (rows.length + 2)).map fun i =>
    [padded.getD i false, padded.getD (i + 1) false,
      padded.getD (i + 2) false].count true == 1

/-- Generation zero consists of four adjacent live rows. -/
def rows : ℕ → List Bool
  | 0 => [true, true, true, true]
  | n + 1 => step (rows n)

/-- Decimal value of the finite binary profile at generation n (offset zero). -/
def a (n : ℕ) : ℕ :=
  Nat.ofDigits 2 ((rows n).map fun b => if b then 1 else 0)

/-- Every generation introduces a prime divisor absent from all earlier ones. -/
theorem main :
    ∀ n : ℕ, ∃ p : ℕ, p.Prime ∧ p ∣ a n ∧ ∀ m < n, ¬ p ∣ a m := by
  sorry

end OMA.S_oeis_a270072
