import OMAStatements.S_mo_24431

namespace OMA.R_mo_24431_R1

open OMA.S_mo_24431

/-- The even-parameter vanishing claim for `F`. -/
def H1 : Prop :=
  ∀ r s N a b : ℤ, r ≠ 0 → s ≠ 0 → Int.gcd r s = 1 → Even a → F r s N a b = 0

/-- The unrestricted-parameter vanishing claim for `G`. -/
def H2 : Prop :=
  ∀ r s N a b : ℤ, r ≠ 0 → s ≠ 0 → Int.gcd r s = 1 → G r s N a b = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_24431.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_24431_R1
