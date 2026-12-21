import OMAStatements.S_oeis_a366870

namespace OMA.R_oeis_a366870_R1

open OMA.S_oeis_a366870
open Filter Topology

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  Tendsto cf atTop (𝓝 slope)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ => (value n : ℝ) / (n : ℝ)) atTop (𝓝 slope)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a366870.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a366870_R1
