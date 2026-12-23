import Mathlib

/-!
# Prime character sums

Source: https://mathoverflow.net/questions/324596
Credit: @GearoidDC

Lecouturier permits a fixed cutoff x = C p with 0 < C < 1. This quantitative
answer takes C = 1/2, threshold 10^9 and coefficient 2. The sum includes
all primes up to the cutoff and the logarithm is natural.
-/

namespace OMA.S_mo_324596

theorem main :
  ∀ (p : ℕ), p.Prime → 10^9 ≤ p → ∀ χ : DirichletCharacter ℂ p, χ.conductor = p →
    ‖∑ r ∈ Nat.primesLE ⌊(p : ℝ) / 2⌋₊, χ (r : ZMod p)‖ ≤
      2 * Real.sqrt p * Real.log p := by
  sorry

end OMA.S_mo_324596
