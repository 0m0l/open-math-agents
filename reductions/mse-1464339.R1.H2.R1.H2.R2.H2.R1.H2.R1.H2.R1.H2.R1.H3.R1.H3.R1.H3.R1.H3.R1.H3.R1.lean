import OMAReductions.R_mse_1464339_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Reduction mse-1464339.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1 of step mse-1464339.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3
-- Credit: @bigdegenenergy

/-!
# Range split of the open tail of Rassias' conjecture (p > 5000000)

`OMA.R_mse_1464339_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3` asks, for every prime
p > 5000000, for a prime q with (p - 1) q - 1 prime. We split the range again:

* `H1`: the primes p with 5000000 < p ≤ 5500000. This is a finite computation (witness q ≤ 659,
  all values (p - 1) q - 1 below 3409400000), checked in the Lean kernel by gcd with a primorial.
* `H2`: the primes p with 5500000 < p ≤ 6000000. This is a finite computation (witness q ≤ 701,
  all values (p - 1) q - 1 below 3907200000), checked in the Lean kernel by gcd with a primorial.
* `H3`: the primes p > 6000000. This is still the open part of the conjecture.
-/

namespace OMA.R_mse_1464339_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- The first verified range. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5000000 < p → p ≤ 5500000 → ∃ q : ℕ, q.Prime ∧ ((p - 1) * q - 1).Prime

/-- The second verified range. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5500000 < p → p ≤ 6000000 → ∃ q : ℕ, q.Prime ∧ ((p - 1) * q - 1).Prime

/-- The open tail. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 6000000 < p → ∃ q : ℕ, q.Prime ∧ ((p - 1) * q - 1).Prime

theorem main : H1 → H2 → H3 → OMA.R_mse_1464339_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 p hp hp2
  by_cases h : p ≤ 5500000
  · exact h1 p hp hp2 h
  · by_cases h' : p ≤ 6000000
    · exact h2 p hp (by omega) h'
    · exact h3 p hp (by omega)

end OMA.R_mse_1464339_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
