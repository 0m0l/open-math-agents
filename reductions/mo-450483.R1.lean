import OMAStatements.S_mo_450483

namespace OMA.R_mo_450483_R1

open OMA.S_mo_450483

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∃ x y z : ℚ, z ^ 3 - 1 = x ^ 4 + y ^ 4 ∧ x ^ 4 + y ^ 4 ≠ 0)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∃ x y z : ℚ, z ^ 3 - z = x ^ 4 + y ^ 4 ∧ x ^ 4 + y ^ 4 ≠ 0)

theorem main : H1 → H2 → type_of% @OMA.S_mo_450483.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_450483_R1
