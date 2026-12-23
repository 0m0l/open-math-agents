import OMAStatements.S_oeis_a273457

namespace OMA.R_oeis_a273457_R1

open OMA.S_oeis_a273457

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  T 15702604

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ m : ℕ, T m → m ≤ 15702604

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273457.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a273457_R1
