import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
-- adapted from proofs/WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R1.H1.R1.H1.R1.H2.R1.H3.lean by @Andolini001

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R1.H1.R1.H1.R1.H2.R1.H3: hypothesis H3 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R1.H1.R1.H1.R1.H2.R1
-- Credit: @Andolini001

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro q t h
  have hInt : t ^ 2 ≤ 4 * (q : ℤ) := by
    have h2 := h t 2
    nlinarith
  have hReal : (t : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by
    exact_mod_cast hInt
  have hsq : |(t : ℝ)| ^ 2 ≤ (2 * Real.sqrt (q : ℝ)) ^ 2 := by
    rw [sq_abs]
    calc
      (t : ℝ) ^ 2 ≤ 4 * (q : ℝ) := hReal
      _ = (2 * Real.sqrt (q : ℝ)) ^ 2 := by
        have hs := Real.sq_sqrt (show 0 ≤ (q : ℝ) by positivity)
        nlinarith
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq
