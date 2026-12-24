import OMAReductions.R_oeis_a032446_R1_H2_R1
import Mathlib

/-! Write `x = p m`; then `p ∤ m`. For each listed `p` (checked case by case), `p` is prime and every
prime factor of `p - 1` lies in `{2, 3, 7}`, hence divides `m` (since `1764 ∣ p m` and `p ∤ 1764`).
So the partner `y = (p - 1) m` has the same prime factors as `m`, and the Euler product formula
(over `ℚ`) gives `φ(y) = (p - 1) φ(m) = φ(x)`; also `0 < y < x`. -/

theorem OMA.solution : OMA.R_oeis_a032446_R1_H2_R1.H1 := by
  rintro k x p a b c d ⟨m, rfl⟩ e
  have ⟨f, g, i, j⟩ : p.Prime ∧ (p - 1).primeFactors ⊆ m.primeFactors ∧ p - 1 ≠ 0 ∧ m ≠ 0 := by
    fin_cases d <;> simp [← Nat.toFinset_factors, Finset.subset_iff] <;> norm_num <;> omega
  refine ⟨(p - 1) * m, by positivity, b ▸ ?_, by simp [*]; omega⟩
  rw [Nat.totient_mul_of_prime_of_not_dvd f fun ⟨t, u⟩ => e ⟨t, u ▸ by ring⟩]
  qify [Nat.totient_eq_mul_prod_factors, Nat.primeFactors_mul i j, Finset.union_eq_right.2 g]
  ring
