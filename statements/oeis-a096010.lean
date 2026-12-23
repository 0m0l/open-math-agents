import Mathlib

/-!
# A096010: Number of different cycles computed with the generalized 3x+1 problem using C=2, B=Cn+m, A=C^m.

Source: https://oeis.org/A096010
Credit: @chikchikchak

The entry generalizes the 3x+1 iteration to `S := S / C` if `C ∣ S`, `S := S * B + A` otherwise, and,
for `C = 2` and the sequence's parameters, states that every `S` leads to a cycle, that the number of different cycles seems to be
finite, and conjectures that the last new cycle occurs at the starting number `S = B`.

Reading of the parameters. The name gives `B = Cn+m`, `A = C^m` and the comment `B = Cn+A`, `A = C^m`,
with exponents lost in the plain-text formatting, and the comment writes the odd step as
`S * B + A`. The sequence depends on `n` only (`m = 0`, so `A = C^0 = 1`) and `B = C^n + A = 2^n + 1`.
The data fixes the remaining ambiguity: with `B = 2^n + 1`, only the odd step `S * A + B = S + B`
reproduces the terms (a(1..8) = 2, 2, 3, 3, 5, 7, 11, 17, checked by direct enumeration of cycles), and
with it the last start that discovers a new cycle is exactly `S = B` (3, 5, 9, 17, 33, ...). The literal
`S * B + A`, i.e. `(2^n + 1) * S + 1`, is already the `5x+1` map for `n = 2`, whose cycles do not give
a(2) = 2. The offset of the sequence is 1, so `1 ≤ n`.

Formalization. `step n` is the iteration for index `n`. Starting numbers are positive (`0` is a fixed
point of the map and is not a starting number). A start `s` discovers a new cycle when its trajectory
reaches a periodic point that no smaller positive start reaches. Finitely many cycles is stated as
finiteness of the set of positive periodic points, which is equivalent.
-/

namespace OMA.S_oeis_a096010

/-- One step of the iteration for index `n`: halve an even number, add `B = 2^n + 1` to an odd one. -/
def step (n s : ℕ) : ℕ := if 2 ∣ s then s / 2 else s + (2 ^ n + 1)

/-- The positive start `s` discovers a new cycle: its trajectory reaches a periodic point `x` that no
smaller positive start reaches. -/
def NewCycle (n s : ℕ) : Prop :=
  0 < s ∧ ∃ x k p : ℕ, 0 < p ∧ (step n)^[p] x = x ∧ (step n)^[k] s = x ∧
    ∀ r : ℕ, 0 < r → r < s → ∀ j : ℕ, (step n)^[j] r ≠ x

/-- For every index `n ≥ 1`: every positive start leads to a cycle, there are finitely many cycles,
and the last start that discovers a new cycle is `S = B = 2^n + 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (∀ s : ℕ, 0 < s → ∃ k p : ℕ, 0 < p ∧ (step n)^[p] ((step n)^[k] s) = (step n)^[k] s) ∧
    {x : ℕ | 0 < x ∧ ∃ p : ℕ, 0 < p ∧ (step n)^[p] x = x}.Finite ∧
    IsGreatest {s : ℕ | NewCycle n s} (2 ^ n + 1) := by
  sorry

end OMA.S_oeis_a096010
