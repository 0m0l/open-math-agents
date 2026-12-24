import OMAReductions.R_mo_515117_R1

namespace OMA.R_mo_515117_R1_H2_R1

/-- Even case of `mo-515117.R1.H2`. -/
def H1 : Prop :=
  ∀ k : ℕ, Even k → 400000 < k →
    ∃ T : Finset ℕ, T.card = 4 ∧
      (∀ b ∈ T, (30*b+11).Prime ∧ (30*b+13).Prime ∧
        (30*b+17).Prime ∧ (30*b+19).Prime) ∧ T.sum id = k

/-- Odd case of `mo-515117.R1.H2`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 400000 < k →
    ∃ T : Finset ℕ, T.card = 4 ∧
      (∀ b ∈ T, (30*b+11).Prime ∧ (30*b+13).Prime ∧
        (30*b+17).Prime ∧ (30*b+19).Prime) ∧ T.sum id = k

theorem main : H1 → H2 → OMA.R_mo_515117_R1.H2 := by
  intro h1 h2 k
  rcases Nat.even_or_odd k with he | ho
  · exact h1 k he
  · exact h2 k ho

end OMA.R_mo_515117_R1_H2_R1
