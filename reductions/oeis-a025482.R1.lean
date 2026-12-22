import OMAStatements.S_oeis_a025482

namespace OMA.R_oeis_a025482_R1

open OMA.S_oeis_a025482

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  a 257 = 17

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, a n ≤ 17

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a025482.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a025482_R1
