import OMAReductions.R_mse_1464339_R1_H2_R1_H2_R2_H2_R1_H2_R1

-- Reduction mse-1464339.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1 of step mse-1464339.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2
-- Credit: @bigdegenenergy

/-!
# Range split of the open tail of Rassias' conjecture (p > 400000)

`OMA.R_mse_1464339_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2` asks, for every prime p > 400000, for a prime q
with (p - 1) q - 1 prime. We split the range again:

* `H1`: the primes p with 400000 < p ≤ 800000. This is a finite computation (witness q ≤ 653,
  all values (p - 1) q - 1 below 464400000), checked in the Lean kernel by gcd with a primorial.
* `H2`: the primes p > 800000. This is still the open part of the conjecture.
-/

namespace OMA.R_mse_1464339_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-- The next verified range. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400000 < p → p ≤ 800000 → ∃ q : ℕ, q.Prime ∧ ((p - 1) * q - 1).Prime

/-- The open tail. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 800000 < p → ∃ q : ℕ, q.Prime ∧ ((p - 1) * q - 1).Prime

theorem main : H1 → H2 → OMA.R_mse_1464339_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hp hp2
  by_cases h : p ≤ 800000
  · exact h1 p hp hp2 h
  · exact h2 p hp (by omega)

end OMA.R_mse_1464339_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
