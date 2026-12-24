import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1_H1_R1

open OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1

/-- Fact 14: recover the last Ore composition. -/
def H1 : Prop := Classical.choose splitsSpec

/-- Lemma 18: a tight proper set contains a standard set. -/
def H2 : Prop :=
  Classical.choose oreBoundsSpec → Classical.choose splitsSpec →
  Classical.choose tightSubsetsSpec

/-- Lemma 19: a coloring that separates a third vertex after deleting an edge. -/
def H3 : Prop :=
  Classical.choose densitySpec → Classical.choose oreBoundsSpec →
  Classical.choose splitsSpec → Classical.choose edgeColoringSpec

/-- Claim 20: a clique of degree-four vertices avoiding a prescribed vertex. -/
def H4 : Prop :=
  Classical.choose oreBoundsSpec → Classical.choose splitsSpec → Classical.choose oreCliqueSpec

theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1.H1 := by
  intro split tight coloring clique density bounds
  exact ⟨split, tight bounds split, coloring density bounds split, clique bounds split⟩

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1_H1_R1
