import OMAReductions.R_mo_34669_R1

namespace OMA.R_mo_34669_R1_H2_R1

/-- Even case of `mo-34669.R1.H2`. -/
def H1 : Prop :=
  ∀ k : ℕ, Even k → 500 < k → OMA.S_mo_34669.d k 0 = 1

/-- Odd case of `mo-34669.R1.H2`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 500 < k → OMA.S_mo_34669.d k 0 = 1

theorem main : H1 → H2 → OMA.R_mo_34669_R1.H2 := by
  intro h1 h2 k
  rcases Nat.even_or_odd k with he | ho
  · exact h1 k he
  · exact h2 k ho

end OMA.R_mo_34669_R1_H2_R1
