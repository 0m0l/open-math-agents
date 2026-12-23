import OMAStatements.S_mo_496970
import Mathlib
open MeasureTheory Complex OMA.S_mo_496970

private noncomputable abbrev termF (μ ν : ProbabilityMeasure ℝ) (t : ℝ) := ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|)

private lemma pt (μ ν : ProbabilityMeasure ℝ) (t : ℝ) : termF μ ν t ≤ fourierDist μ ν := by
  refine le_ciSup (f := termF μ ν) ?_ t
  refine ⟨2, ?_⟩
  rintro _ ⟨s, rfl⟩
  apply (div_le_iff₀ (Real.exp_pos _)).2
  have h : 1 ≤ Real.exp (2 * |s|) := Real.one_le_exp (by positivity)
  calc
    _ ≤ ‖charFun (μ : Measure ℝ) s‖ + ‖charFun (ν : Measure ℝ) s‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (norm_charFun_le_one s) (norm_charFun_le_one s)
    _ ≤ _ := by linarith

theorem OMA.solution : type_of% @OMA.S_mo_496970.main := by
  refine ⟨fun μ ν => le_trans (div_nonneg (norm_nonneg _) (Real.exp_pos _).le) (pt μ ν 0), ?_, ?_, ?_, ?_⟩
  · intro μ ν
    constructor
    · intro h
      apply ProbabilityMeasure.toMeasure_injective
      apply Measure.ext_of_charFun
      funext t
      have ht := pt μ ν t
      rw [h] at ht
      have hn := (div_le_iff₀ (Real.exp_pos _)).1 ht
      simpa [sub_eq_zero] using hn
    · rintro rfl
      simp [fourierDist]
  · intro μ ν
    unfold fourierDist
    simp_rw [norm_sub_rev (charFun (μ : Measure ℝ) _)]
  · intro μ ν ξ
    apply ciSup_le
    intro t
    calc
      _ ≤ (‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ + ‖charFun (ν : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖) / Real.exp (2 * |t|) := div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) (Real.exp_pos _).le
      _ ≤ _ := by rw [add_div]; exact add_le_add (pt μ ν t) (pt ν ξ t)
  · intro n C μ ν _ _ _ _ h
    apply ciSup_le
    intro t
    apply (div_le_iff₀ (Real.exp_pos _)).2
    have H := h (fun z => Complex.exp (↑t * z * I)) (Real.exp (2 * |t|)) (by fun_prop) (by
      intro z hz
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hz' : ‖z‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      calc
        _ ≤ ‖(t : ℂ) * z * I‖ := Complex.re_le_norm _
        _ ≤ _ := by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; nlinarith [mul_nonneg (abs_nonneg t) (sub_nonneg.mpr hz'.le)])
    simpa [charFun_apply, mul_comm (t : ℂ)] using H
