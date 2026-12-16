import OMAStatements.S_oeis_a180346

namespace OMA.R_oeis_a180346_R1

open OMA.S_oeis_a180346

/-- Every term at index `28` exceeds the displayed prime. -/
def H1 : Prop := ∀ p, IsTermAt 28 p → prime 2331600000 < p

/-- The largest term is `18973`. -/
def H2 : Prop := IsGreatest {p | IsTerm p} 18973

/-- Every term belongs to the explicitly listed set. -/
def H3 : Prop := ∀ p, IsTerm p → p ∈ listedTerms

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a180346.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a180346_R1
