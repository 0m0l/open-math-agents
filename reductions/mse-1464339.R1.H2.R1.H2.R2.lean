import OMAReductions.R_mse_1464339_R1_H2_R1

-- Reduction mse-1464339.R1.H2.R1.H2.R2 of step mse-1464339.R1.H2.R1.H2
-- Credit: @bigdegenenergy

/-!
# Range split of the open tail of Rassias' conjecture (p > 50000)

`OMA.R_mse_1464339_R1_H2_R1.H2` asks, for every prime p > 50000, for a prime q with
(p - 1) q - 1 prime. We split the range again:

* `H1`: the primes p with 50000 < p ≤ 100000. This is a finite computation (witness q ≤ 443,
  all values (p - 1) q - 1 below 26300000), checked in the Lean kernel against a bitset sieve.
* `H2`: the primes p > 100000. This is still the open part of the conjecture.
-/

namespace OMA.R_mse_1464339_R1_H2_R1_H2_R2

/-- The next verified range. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 50000 < p → p ≤ 100000 → ∃ q : ℕ, q.Prime ∧ ((p - 1) * q - 1).Prime

/-- The open tail. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 < p → ∃ q : ℕ, q.Prime ∧ ((p - 1) * q - 1).Prime

theorem main : H1 → H2 → OMA.R_mse_1464339_R1_H2_R1.H2 := by
  intro h1 h2 p hp hp2
  by_cases h : p ≤ 100000
  · exact h1 p hp hp2 h
  · exact h2 p hp (by omega)

end OMA.R_mse_1464339_R1_H2_R1_H2_R2
