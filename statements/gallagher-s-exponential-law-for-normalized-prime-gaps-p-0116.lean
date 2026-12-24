import Mathlib

/-!
# Gallagher's exponential law for normalized prime gaps

Source: https://doi.org/10.1112/S0025579300016442
Credit: @SkylerIreland

Let `p_n` be the `n`-th prime. Is it true that for every real `λ > 0`
`lim_{N → ∞} (1/N) #{n ≤ N : p_{n+1} - p_n > λ log p_n} = e^(-λ)`?

Primes are indexed from `1` (`p_1 = 2`): `p n = Nat.nth Nat.Prime (n - 1)`, and `n` runs over
`1, …, N`. The parameter `λ` is written `c` below.
-/

namespace OMA.S_gallagher_s_exponential_law_for_normalized_prime_gaps_p_0116

open Filter Topology

/-- The `n`-th prime, `p 1 = 2`. -/
noncomputable def p (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

theorem main : ∀ c : ℝ, 0 < c →
    Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter fun n : ℕ =>
        c * Real.log (p n) < ((p (n + 1) : ℝ) - p n)).card : ℝ) / N)
      atTop (𝓝 (Real.exp (-c))) := by
  sorry

end OMA.S_gallagher_s_exponential_law_for_normalized_prime_gaps_p_0116
