import OMAStatements.S_oeis_a128508

namespace OMA.R_oeis_a128508_R1

open OMA.S_oeis_a128508

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  a 1 = 0

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → a (n + 1) = a n + d n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a128508.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a128508_R1
