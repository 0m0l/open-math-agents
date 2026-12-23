import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1_H3_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R1.H3.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R1.H3.R1
-- Credit: @Andolini001

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1_H3_R1.H2 := by
  intro s hs n
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
      rcases ih with ⟨t, ht⟩
      rcases hs n with ⟨q, hq⟩
      refine ⟨t * q, ?_⟩
      rw [ht, hq]
      ring
