import OMAReductions.R_mo_200605_R1_H1_R1

namespace OMA.R_mo_200605_R1_H1_R1_H2_R1

/-- Unit parameter `u = 1`: local fifth-power valuation congruence solved by `(a, b, c, d) = (1, 1, 1, 1)`. -/
def H1 : Prop :=
  ∀ u : ℕ, u = 1 → (∀ k : ℕ, 2 ≤ k → ¬ k ^ 5 ∣ u) →
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a.Coprime b ∧ c.Coprime d ∧
      ∀ p : ℕ, p.Prime → (a ^ 5 + b ^ 5).factorization p ≡
        u.factorization p + (c ^ 5 + d ^ 5).factorization p [MOD 5]

/-- Remaining fifth-power-free parameters `2 ≤ u`. -/
def H2 : Prop :=
  ∀ u : ℕ, 2 ≤ u → (∀ k : ℕ, 2 ≤ k → ¬ k ^ 5 ∣ u) →
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a.Coprime b ∧ c.Coprime d ∧
      ∀ p : ℕ, p.Prime → (a ^ 5 + b ^ 5).factorization p ≡
        u.factorization p + (c ^ 5 + d ^ 5).factorization p [MOD 5]

theorem main : H1 → H2 → OMA.R_mo_200605_R1_H1_R1.H2 := by
  intro h1 h2 u hu hfree
  by_cases h : u = 1
  · exact h1 u h hfree
  · exact h2 u (by omega) hfree

end OMA.R_mo_200605_R1_H1_R1_H2_R1
