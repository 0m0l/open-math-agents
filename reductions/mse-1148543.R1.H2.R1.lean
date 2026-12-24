import OMAReductions.R_mse_1148543_R1

namespace OMA.R_mse_1148543_R1_H2_R1

/-- Case `p % 4 = 1` of `mse-1148543.R1.H2`. -/
def H1 : Prop :=
  ∀ p : ℕ, p % 4 = 1 → 10000 ≤ p → p.Prime → (p + 2).Prime → 12 < p + (p + 2) →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p

/-- Case `p % 4 = 3` of `mse-1148543.R1.H2`. -/
def H2 : Prop :=
  ∀ p : ℕ, p % 4 = 3 → 10000 ≤ p → p.Prime → (p + 2).Prime → 12 < p + (p + 2) →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p

/-- Even case of `mse-1148543.R1.H2`. -/
def H3 : Prop :=
  ∀ p : ℕ, Even p → 10000 ≤ p → p.Prime → (p + 2).Prime → 12 < p + (p + 2) →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p

theorem main : H1 → H2 → H3 → OMA.R_mse_1148543_R1.H2 := by
  intro h1 h2 h3 p
  have hmod : p % 4 = 1 ∨ p % 4 = 3 ∨ Even p := by
    rcases Nat.even_or_odd p with he | ho
    · exact Or.inr (Or.inr he)
    · rcases Nat.odd_iff.mp ho with h2
      have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases h4 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  rcases hmod with h | h | h
  · exact h1 p h
  · exact h2 p h
  · exact h3 p h

end OMA.R_mse_1148543_R1_H2_R1
