import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2

open Complex

theorem continuous_fourth :
    Continuous (fun t : ℝ => (‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4)) := by
  have hz : Continuous (fun t : ℝ => riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hn : (1 / 2 : ℂ) + I * (t : ℂ) ≠ 1 := by
      intro h
      have hr := congrArg Complex.re h
      norm_num [Complex.add_re, Complex.mul_re] at hr
    exact ContinuousAt.comp (g := riemannZeta)
      (f := fun u : ℝ => (1 / 2 : ℂ) + I * (u : ℂ))
      (differentiableAt_riemannZeta hn).continuousAt (by fun_prop)
  exact hz.norm.pow 4

end OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro R
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2.continuous_fourth.continuousOn
  exact ⟨C, fun t h0 h1 => (Real.le_norm_self _).trans (hC t ⟨h0, h1⟩)⟩
