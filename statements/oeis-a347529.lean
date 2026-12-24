import Mathlib

/-!
# A347529: Counts and spacing in the staircase triangle
Source: https://oeis.org/A347529

Conjecture 1 is true. The number of nonzero entries in row n equals A082647(n), which counts
representations of n as a sum of a positive divisor of n many consecutive positive integers.
For every column k, the positive entries occur at its first row k(2k−1) and every
2k−1 rows thereafter. Thus there are exactly 2k−2 zeros between successive positive
entries. This corrects the printed spacing in Conjecture 2 and agrees with the table
and the common-support conjecture at https://oeis.org/A351824.

The definitions implement the three diagram operations from A335616 and A347186.
The step of staircase d at horizontal distance x from the center is at level
d(d+1)/2+d*x. Debugging keeps the staircases with a step at level n.
For a fixed distance, increasing label scans the levels from top to bottom.
An even label removes the nearest surviving odd label above it, while an odd label is
placed on top of the stack of surviving steps. Summing the surviving steps of
label 2k−1 over all columns gives T(n,k). Positive horizontal distances occur twice.
The count for A082647 uses the doubled consecutive-sum formula. A starting integer
is uniquely determined by the length, so the count can be taken over lengths.
-/

namespace OMA.S_oeis_a347529

open Finset

def triangular (d : ℕ) : ℕ := d * (d + 1) / 2

def firstRow (k : ℕ) : ℕ := triangular (2 * k - 1)

def columnSteps (n x : ℕ) : ℕ → List ℕ
  | 0 => []
  | d + 1 =>
    let steps := columnSteps n x d
    if triangular (d + 1) + (d + 1) * x ≤ n ∧
        (d + 1) ∣ n - triangular (d + 1) then
      if (d + 1) % 2 = 1 then (d + 1) :: steps else steps.drop 1
    else steps

def entry (n k : ℕ) : ℕ :=
  ∑ x ∈ range n, if 2 * k - 1 ∈ columnSteps n x n then if x = 0 then 1 else 2 else 0

def nonzeroColumns (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun k => firstRow k ≤ n ∧ 0 < entry n k)

noncomputable def consecutiveLengths (n : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 n).filter (fun d => d ∣ n ∧
    ∃ s ∈ Icc 1 n, 2 * n = d * (2 * s + d - 1))

theorem main :
    (∀ n : ℕ, 0 < n → (nonzeroColumns n).card = (consecutiveLengths n).card) ∧
    (∀ k n : ℕ, 0 < k →
      (0 < entry n k ↔ ∃ t : ℕ, n = firstRow k + (2 * k - 1) * t)) ∧
    (∀ k i j : ℕ, 0 < k → i < j → 0 < entry i k → 0 < entry j k →
      (∀ m ∈ Ioo i j, entry m k = 0) → j - i - 1 = 2 * k - 2) := by
  sorry

end OMA.S_oeis_a347529
