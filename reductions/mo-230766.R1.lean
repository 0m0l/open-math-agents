import OMAStatements.S_mo_230766

namespace OMA.R_mo_230766_R1

open OMA.S_mo_230766

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  Admits 3

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ d : ℕ, 3 < d → Admits d

theorem main : H1 → H2 → type_of% @OMA.S_mo_230766.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_230766_R1
