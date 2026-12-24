import OMAReductions.R_Selfridge_selfridge_seq_conjecture_R2

-- Step Selfridge.selfridge_seq_conjecture.R2.H2: hypothesis H2 of reduction Selfridge.selfridge_seq_conjecture.R2
-- Credit: @derek1403
-- The transfer is the upstream theorem `selfridge_seq_conjecture.variants.sufficient_condition`.

theorem OMA.solution : OMA.R_Selfridge_selfridge_seq_conjecture_R2.H2 := by
  rintro ⟨n, hn, hp⟩
  exact Selfridge.selfridge_seq_conjecture.variants.sufficient_condition n hp.prime hn
