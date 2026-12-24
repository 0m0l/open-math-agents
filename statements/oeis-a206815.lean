import Mathlib

namespace OMA.S_oeis_a206815

def squareSum (k : ℕ) : ℕ := k * (k + 1) * (2 * k + 1) / 6

/-- A206827 counts solutions in the positive residues below n. -/
def squareSolutions (n : ℕ) : ℕ :=
  ((Finset.Ico 1 n).filter fun k => squareSum k % n = squareSum n % n).card

/-- A206828 counts the corresponding central binomial congruence. -/
def binomialSolutions (n : ℕ) : ℕ :=
  ((Finset.Ico 1 n).filter fun k => (2*k).choose k % n = (2*n).choose n % n).card

/-- The boundedness claim for the two sequence identifiers printed
in the A206815 comment. Both sequences start at index 2. -/
theorem main : ∀ n ≥ 2, squareSolutions n ∈ ({1,2,3} : Finset ℕ) ∧
    binomialSolutions n ∈ ({1,2,3} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a206815
