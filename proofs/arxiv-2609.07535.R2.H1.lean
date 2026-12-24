import OMAReductions.R_arxiv_2609_07535_R2
import Mathlib

theorem OMA.solution : OMA.R_arxiv_2609_07535_R2.H1 := by
  intro M p P x t hM hdual hx hp h
  have hlow : 0.95788 ≤ p := by linarith
  have aux : p ≤ P + (4/3:ℝ)*(1-P)^2 := by
    linarith only [h, congrArg (fun a : ℝ => a*t^2) hx, sq_nonneg (3*x*t-2*(1-P))]
  by_contra! hsmall
  have left : 0.478 ≤ P := by linarith
  linarith only [aux, hlow, hsmall,
    mul_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr hsmall)]
