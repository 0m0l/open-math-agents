import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

open Complex MeasureTheory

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

theorem norm_twisted (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (t : ℝ) :
    ‖(((‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4 : ℝ) : ℂ) * ((a : ℂ) ^ (I * (t : ℂ)) *
      (b : ℂ) ^ (-(I * (t : ℂ)))))‖ = (‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4) := by
  have hf : 0 ≤ (‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4) := by positivity
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hf,
    Complex.norm_natCast_cpow_of_pos (by omega), Complex.norm_natCast_cpow_of_pos (by omega)]
  simp

end OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

open Complex MeasureTheory in
theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro Y
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (2 * Y))).exists_bound_of_continuousOn
    OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2.continuous_fourth.continuousOn
  refine ⟨(|M| + 1) * (|Y| + 1), by positivity, ?_⟩
  intro X hX hXY a b ha hb
  have hX0 : 0 < X := by linarith
  have hpt : ∀ t ∈ Set.uIoc X (2 * X),
      ‖((Real.smoothTransition ((t - X) / (X ^ (19 / 20 : ℝ) / 4)) *
        Real.smoothTransition ((2 * X - t) / (X ^ (19 / 20 : ℝ) / 4)) : ℝ) : ℂ) *
          (((‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4 : ℝ) : ℂ) * ((a : ℂ) ^ (I * (t : ℂ)) *
            (b : ℂ) ^ (-(I * (t : ℂ)))))‖ ≤ |M| + 1 := by
    intro t ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    have htI : t ∈ Set.Icc (0 : ℝ) (2 * Y) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hb' := hM t htI
    have hw0 : 0 ≤ Real.smoothTransition ((t - X) / (X ^ (19 / 20 : ℝ) / 4)) *
        Real.smoothTransition ((2 * X - t) / (X ^ (19 / 20 : ℝ) / 4)) :=
      mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have hw1 : Real.smoothTransition ((t - X) / (X ^ (19 / 20 : ℝ) / 4)) *
        Real.smoothTransition ((2 * X - t) / (X ^ (19 / 20 : ℝ) / 4)) ≤ 1 :=
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0,
      OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2.norm_twisted a b ha hb t]
    have hf0 : 0 ≤ ‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hf0] at hb'
    have hMabs : M ≤ |M| := le_abs_self M
    calc _ ≤ 1 * ‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4 :=
          mul_le_mul_of_nonneg_right hw1 hf0
      _ ≤ |M| + 1 := by linarith
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [show 2 * X - X = X by ring, abs_of_pos hX0] at hI
  refine hI.trans ?_
  have hY : X ≤ |Y| + 1 := by linarith [le_abs_self Y]
  exact mul_le_mul_of_nonneg_left hY (by positivity)
