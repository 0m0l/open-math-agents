import OMAReductions.R_mo_123126_R1

namespace OMA.R_mo_123126_R1_H2_R1

/-- Even case of `mo-123126.R1.H2`. -/
def H1 : Prop :=
  ∀ k : ℕ, Even k → ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B →
    (k + 1) * {d ∈ OMA.S_mo_123126.rankOneFamily B |
      ¬ OMA.S_mo_123126.surjectiveModTorsion d}.ncard ≤
      (OMA.S_mo_123126.rankOneFamily B).ncard

/-- Odd case of `mo-123126.R1.H2`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B →
    (k + 1) * {d ∈ OMA.S_mo_123126.rankOneFamily B |
      ¬ OMA.S_mo_123126.surjectiveModTorsion d}.ncard ≤
      (OMA.S_mo_123126.rankOneFamily B).ncard

theorem main : H1 → H2 → OMA.R_mo_123126_R1.H2 := by
  intro h1 h2 k
  rcases Nat.even_or_odd k with he | ho
  · exact h1 k he
  · exact h2 k ho

end OMA.R_mo_123126_R1_H2_R1
