import OMAReductions.R_OeisA159829_conjecture2_R1
-- Step OeisA159829.conjecture2.R1.H1: hypothesis H1 of reduction OeisA159829.conjecture2.R1
-- Credit: @muhuuh
-- infinite_of_count adapted from our proof of Erdos291.erdos_291.parts.i.R2.H1 (@muhuuh)

theorem OMA.solution : OMA.R_OeisA159829_conjecture2_R1.H1 := by
  intro h k hk hf
  obtain ⟨N, hN⟩ := h k hk (hf.toFinset.card + 1)
  exact Nat.not_succ_le_self _
    (hN.trans ((Set.ncard_le_ncard Set.inter_subset_left hf).trans_eq (Set.ncard_eq_toFinset_card _ hf)))
