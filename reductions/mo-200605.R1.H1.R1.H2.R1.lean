import OMAReductions.R_mo_200605_R1_H1_R1

namespace OMA.R_mo_200605_R1_H1_R1_H2_R1

/-- Even case of `mo-200605.R1.H1.R1.H2`. -/
def H1 : Prop :=
  ∀ u : ℕ, Even u → 0 < u → (∀ k : ℕ, 2 ≤ k → ¬ k ^ 5 ∣ u) →
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a.Coprime b ∧ c.Coprime d ∧
      ∀ p : ℕ, p.Prime → (a ^ 5 + b ^ 5).factorization p ≡
        u.factorization p + (c ^ 5 + d ^ 5).factorization p [MOD 5]

/-- Odd case of `mo-200605.R1.H1.R1.H2`. -/
def H2 : Prop :=
  ∀ u : ℕ, Odd u → 0 < u → (∀ k : ℕ, 2 ≤ k → ¬ k ^ 5 ∣ u) →
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a.Coprime b ∧ c.Coprime d ∧
      ∀ p : ℕ, p.Prime → (a ^ 5 + b ^ 5).factorization p ≡
        u.factorization p + (c ^ 5 + d ^ 5).factorization p [MOD 5]

theorem main : H1 → H2 → OMA.R_mo_200605_R1_H1_R1.H2 := by
  intro h1 h2 u
  rcases Nat.even_or_odd u with he | ho
  · exact h1 u he
  · exact h2 u ho

end OMA.R_mo_200605_R1_H1_R1_H2_R1
