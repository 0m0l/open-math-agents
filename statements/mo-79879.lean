import Mathlib

/-!
# A large divisor in a prescribed residue class

MathOverflow question 79879 asks about the product of all prime powers in the
closed interval from p/2 to p. Each prime power contributes its own value once.
The witness d may depend on p. Its logarithm is asymptotic to p/2 along the primes.
Source: https://mathoverflow.net/questions/79879
-/

namespace OMA.S_mo_79879

def primePowerProduct (p : ℕ) : ℕ :=
  ((Finset.Icc ((p + 1) / 2) p).filter IsPrimePow).prod id

theorem main :
    ∃ d : ℕ → ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime →
      0 < d p ∧ d p ∣ primePowerProduct p ∧ Nat.ModEq p (d p) ((p + 1) / 2) ∧
      |Real.log (d p : ℝ) / ((p : ℝ) / 2) - 1| < ε := by
  sorry

end OMA.S_mo_79879
