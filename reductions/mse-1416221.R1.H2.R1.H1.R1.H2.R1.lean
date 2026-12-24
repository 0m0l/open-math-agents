import OMAReductions.R_mse_1416221_R1_H2_R1_H1_R1

namespace OMA.R_mse_1416221_R1_H2_R1_H1_R1_H2_R1

/-- Case `q % 4 = 1` of `mse-1416221.R1.H2.R1.H1.R1.H2`. -/
def H1 : Prop :=
  ∀ q : ℕ, q % 4 = 1 → q.Prime → 2 < q →
    9 ^ (2 ^ (q - 1) - 1) % (2 ^ q - 1) = 1 → (2 ^ q - 1).Prime

/-- Case `q % 4 = 3` of `mse-1416221.R1.H2.R1.H1.R1.H2`. -/
def H2 : Prop :=
  ∀ q : ℕ, q % 4 = 3 → q.Prime → 2 < q →
    9 ^ (2 ^ (q - 1) - 1) % (2 ^ q - 1) = 1 → (2 ^ q - 1).Prime

/-- Even case of `mse-1416221.R1.H2.R1.H1.R1.H2`. -/
def H3 : Prop :=
  ∀ q : ℕ, Even q → q.Prime → 2 < q →
    9 ^ (2 ^ (q - 1) - 1) % (2 ^ q - 1) = 1 → (2 ^ q - 1).Prime

theorem main : H1 → H2 → H3 → OMA.R_mse_1416221_R1_H2_R1_H1_R1.H2 := by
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

end OMA.R_mse_1416221_R1_H2_R1_H1_R1_H2_R1
