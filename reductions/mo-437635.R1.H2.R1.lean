import OMAReductions.R_mo_437635_R1

namespace OMA.R_mo_437635_R1_H2_R1

/-- Case `q % 4 = 1` of `mo-437635.R1.H2`. -/
def H1 : Prop :=
  ∀ q : ℕ, q % 4 = 1 → q.Prime → 5 < q → q % 3 = 2 → (q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) →
    (q % 8 = 7 ∨ (q % 8 = 5 ∧ (q % 5 = 2 ∨ q % 5 = 3))) →
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ∃ x y : ℤ, x ^ 2 + (p : ℤ) * y ^ 2 = q

/-- Case `q % 4 = 3` of `mo-437635.R1.H2`. -/
def H2 : Prop :=
  ∀ q : ℕ, q % 4 = 3 → q.Prime → 5 < q → q % 3 = 2 → (q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) →
    (q % 8 = 7 ∨ (q % 8 = 5 ∧ (q % 5 = 2 ∨ q % 5 = 3))) →
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ∃ x y : ℤ, x ^ 2 + (p : ℤ) * y ^ 2 = q

/-- Even case of `mo-437635.R1.H2`. -/
def H3 : Prop :=
  ∀ q : ℕ, Even q → q.Prime → 5 < q → q % 3 = 2 → (q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) →
    (q % 8 = 7 ∨ (q % 8 = 5 ∧ (q % 5 = 2 ∨ q % 5 = 3))) →
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ∃ x y : ℤ, x ^ 2 + (p : ℤ) * y ^ 2 = q

theorem main : H1 → H2 → H3 → OMA.R_mo_437635_R1.H2 := by
  intro h1 h2 h3 q
  have hmod : q % 4 = 1 ∨ q % 4 = 3 ∨ Even q := by
    rcases Nat.even_or_odd q with he | ho
    · exact Or.inr (Or.inr he)
    · rcases Nat.odd_iff.mp ho with h2
      have h4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rcases h4 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  rcases hmod with h | h | h
  · exact h1 q h
  · exact h2 q h
  · exact h3 q h

end OMA.R_mo_437635_R1_H2_R1
