import OMAStatements.S_oeis_a356376

namespace OMA.R_oeis_a356376_R1

open OMA.S_oeis_a356376

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ m, 0 < m → m ≠ 2 → ∃! n, d n = m)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n, d n ≠ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356376.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a356376_R1
