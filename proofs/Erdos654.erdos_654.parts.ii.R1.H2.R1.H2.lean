import OMAReductions.R_Erdos654_erdos_654_parts_ii_R1_H2_R1

/-! Pigeonhole: if every `f i ≤ a`, then `∑ f i ≤ ∑ a` (`Finset.sum_le_sum`), contradicting the
strict inequality. -/

theorem OMA.solution : OMA.R_Erdos654_erdos_654_parts_ii_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos654_erdos_654_parts_ii_R1_H2_R1.H2
  intro ι _ a f h
  by_contra hc
  simp only [not_exists, not_lt] at hc
  exact absurd h (not_lt.mpr (Finset.sum_le_sum fun i _ => hc i))
