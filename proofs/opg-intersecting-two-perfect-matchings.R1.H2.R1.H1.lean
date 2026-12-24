import OMAReductions.R_opg_intersecting_two_perfect_matchings_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_opg_intersecting_two_perfect_matchings_R1_H2_R1.H1 := by
  intro V _ G _ _ _ M₁ _ ⟨M₂, hM₂, hEmpty⟩
  refine ⟨M₂, hM₂, ?_⟩
  rintro ⟨S, hsub, hodd⟩
  rw [hEmpty, Set.subset_empty_iff] at hsub
  rw [hsub, Set.ncard_empty] at hodd
  exact Nat.not_odd_zero hodd
