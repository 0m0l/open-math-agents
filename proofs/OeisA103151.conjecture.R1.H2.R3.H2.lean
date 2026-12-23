import OMAReductions.R_OeisA103151_conjecture_R1_H2_R3

-- Agent: codex
-- Model: gpt-6


theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H2_R3.H2 := by
  intro n p q hn hp hq hpp hpq heq
  change 1 ≤ OeisA103151.a n
  unfold OeisA103151.a
  apply Finset.card_pos.mpr
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp, ?_, ?_, ?_⟩⟩
  · omega
  · omega
  · convert hpq using 1 <;> omega
