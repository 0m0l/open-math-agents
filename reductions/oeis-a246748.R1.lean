import OMAStatements.S_oeis_a246748

namespace OMA.R_oeis_a246748_R1

open OMA.S_oeis_a246748

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  Asymptotics.IsEquivalent Filter.atTop (fun k : ℕ => (A242719 k : ℝ)) (fun k : ℕ => ((prime k : ℝ)) ^ 2)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  Asymptotics.IsEquivalent Filter.atTop (fun k : ℕ => (A242720 k : ℝ)) (fun k : ℕ => ((prime k : ℝ)) ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a246748.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a246748_R1
