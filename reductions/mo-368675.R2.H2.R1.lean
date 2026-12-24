import OMAReductions.R_mo_368675_R2

namespace OMA.R_mo_368675_R2_H2_R1

/-- Residue class `n % 3 = 0` of `mo-368675.R2.H2`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 3 = 0 → 1 < n → Odd n → ArithmeticFunction.sigma 1 n = 2 * n →
    ∃ p : ℕ, p.Prime ∧ n.factorization p = 1

/-- Residue class `n % 3 = 1` of `mo-368675.R2.H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 3 = 1 → 1 < n → Odd n → ArithmeticFunction.sigma 1 n = 2 * n →
    ∃ p : ℕ, p.Prime ∧ n.factorization p = 1

/-- Residue class `n % 3 = 2` of `mo-368675.R2.H2`. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 3 = 2 → 1 < n → Odd n → ArithmeticFunction.sigma 1 n = 2 * n →
    ∃ p : ℕ, p.Prime ∧ n.factorization p = 1

theorem main : H1 → H2 → H3 → OMA.R_mo_368675_R2.H2 := by
  intro h1 h2 h3 n
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · exact h1 n hm
  · exact h2 n hm
  · exact h3 n hm

end OMA.R_mo_368675_R2_H2_R1
