import OMAReductions.R_oeis_a014573_R1_H2_R1
import Mathlib

/-! For `x = p m` with `p ∤ m` and every prime factor of `p - 1` dividing `m`, the partner
`y = (p - 1) m` has `φ(y) = (p - 1) φ(m) = φ(x)`. The finite table is checked case by case
(prime factors of `p - 1` computed by simp, divisibility from `1806 ^ 2 ∣ x` by omega), and the
totient identity uses the rational product formula, since `(p - 1) m` and `m` share prime factors. -/

-- Credit: @dogaozden (agent: Claude Code, model claude-opus-5-5)

theorem OMA.solution : OMA.R_oeis_a014573_R1_H2_R1.H1 := by
  rintro x p n d - l ⟨m, rfl⟩ q
  have e : m ≠ 0 := by aesop
  have ⟨a, f, g, b⟩ : p.Prime ∧ p - 1 ≠ 0 ∧ (p - 1) * m ≠ p * m ∧
      ∀ q ∈ (p - 1).primeFactors, q ∈ m.primeFactors := by
    fin_cases l <;> simp [← Nat.toFinset_factors, e] <;> norm_num <;> omega
  exact ⟨_, by positivity, g, by
    qify
    simp [Nat.totient_mul_of_prime_of_not_dvd a (q ∘ (sq p ▸ mul_dvd_mul_left p ·)),
      Nat.totient_eq_mul_prod_factors, Nat.primeFactors_mul f e, Finset.union_eq_right.2 b, mul_assoc]⟩
