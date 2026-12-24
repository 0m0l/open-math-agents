import OMAReductions.R_mo_338884_R1

namespace OMA.R_mo_338884_R1_H2_R1

/-- Even case of `mo-338884.R1.H2`. -/
def H1 : Prop :=
  ∀ k : ℕ, Even k → 1 ≤ k → Transcendental ℚ (riemannZeta (2*k+1))

/-- Odd case of `mo-338884.R1.H2`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 1 ≤ k → Transcendental ℚ (riemannZeta (2*k+1))

theorem main : H1 → H2 → OMA.R_mo_338884_R1.H2 := by
  intro h1 h2 k
  rcases Nat.even_or_odd k with he | ho
  · exact h1 k he
  · exact h2 k ho

end OMA.R_mo_338884_R1_H2_R1
