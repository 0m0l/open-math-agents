import OMAReductions.R_mo_265667_R1

namespace OMA.R_mo_265667_R1_H2_R1

/-- Even case of `mo-265667.R1.H2`. -/
def H1 : Prop :=
  ∀ d : ℕ, Even d → 2 ≤ d → IsConnected (OMA.S_mo_265667.diffOneZero d)

/-- Odd case of `mo-265667.R1.H2`. -/
def H2 : Prop :=
  ∀ d : ℕ, Odd d → 2 ≤ d → IsConnected (OMA.S_mo_265667.diffOneZero d)

theorem main : H1 → H2 → OMA.R_mo_265667_R1.H2 := by
  intro h1 h2 d
  rcases Nat.even_or_odd d with he | ho
  · exact h1 d he
  · exact h2 d ho

end OMA.R_mo_265667_R1_H2_R1
