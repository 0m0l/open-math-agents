import OMAReductions.R_oeis_a383586_R1

namespace OMA.R_oeis_a383586_R1_H1_R1

open OMA.S_oeis_a383586

/-- The exact diameter at total 39. -/
def H1 : Prop := hasDiameter 39 3

/-- The exact diameter at total 86. -/
def H2 : Prop := hasDiameter 86 4

/-- The remaining larger exact diameters. -/
def H3 : Prop :=
  hasDiameter 204 5 ∧ hasDiameter 472 6 ∧ hasDiameter 1180 7 ∧
    hasDiameter 2876 8 ∧ hasDiameter 6880 9 ∧ hasDiameter 17496 10

theorem main : H1 → H2 → H3 → OMA.R_oeis_a383586_R1.H1 := by
  intro h39 h86 hlarge
  exact ⟨h39, h86, hlarge⟩

end OMA.R_oeis_a383586_R1_H1_R1
