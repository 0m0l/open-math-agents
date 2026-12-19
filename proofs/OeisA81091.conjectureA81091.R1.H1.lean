import OMAReductions.R_OeisA81091_conjectureA81091_R1

theorem OMA.solution : OMA.R_OeisA81091_conjectureA81091_R1.H1 := by
  intro M hM
  refine ⟨1048609, by omega, by decide, ?_⟩
  unfold OeisA81091.A OeisA81091.isPrimeBitsSet
  exact ⟨by norm_num, rfl⟩
