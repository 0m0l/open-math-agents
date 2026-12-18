import OMAStatements.S_oeis_a259226

namespace OMA.R_oeis_a259226_R1

open OMA.S_oeis_a259226

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, InA259226 n → n ≤ 9867)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  InA259226 9867

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259226.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a259226_R1
