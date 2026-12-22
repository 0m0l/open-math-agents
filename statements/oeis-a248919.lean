import Mathlib

namespace OMA.S_oeis_a248919

/-- Append `k` copies of the digit 3 to the decimal expansion of `p`. -/
private def appendThrees (p k : ℕ) : ℕ :=
  p * 10 ^ k + (10 ^ k - 1) / 3

private def firstPrimeExtension (p k : ℕ) : Prop :=
  0 < k ∧ (appendThrees p k).Prime ∧
    ∀ j : ℕ, 0 < j → j < k → ¬ (appendThrees p j).Prime

/-- Shevelev's conjecture from OEIS A248919 (https://oeis.org/A248919).
There are infinitely many record holders for the number of appended
3s needed to obtain a prime. This is equivalent to the finite first
extension lengths of prime starting values being unbounded. -/
theorem main :
    ∀ bound : ℕ, ∃ p k : ℕ, p.Prime ∧ bound < k ∧ firstPrimeExtension p k := by
  sorry

end OMA.S_oeis_a248919
