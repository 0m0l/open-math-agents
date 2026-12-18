import OMAStatements.S_mo_194860
import Mathlib

open OMA.S_mo_194860 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194860.main) := by
  intro h
  have hlag : ∀ T, lag 1 T ↔ lag 2 T := by
    intro T
    simp only [lag, omega]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun u hu v hv => ?_⟩
      have := h2 u hu v hv
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun u hu v hv => ?_⟩
      have := h2 u hu v hv
      linarith
  obtain ⟨f, g, hbij, -, -, -, hf, -, hω⟩ :=
    h (Metric.ball 0 1) Metric.isOpen_ball 1 2 one_pos two_pos hlag
  set U : Set Plane := Metric.ball 0 1 with hU
  have hdet : ∀ x ∈ U, (fderiv ℝ f x).det = 1 / 2 := by
    intro x hx
    have h1 := hω x hx (Pi.single 0 1) (Pi.single 1 1)
    simp only [omega] at h1
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
    simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
    simp at h1
    linarith
  have hderiv : ∀ x ∈ U, HasFDerivWithinAt f (fderiv ℝ f x) U x := by
    intro x hx
    have hd : DifferentiableAt ℝ f x :=
      (hf.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hx)
    exact hd.hasFDerivAt.hasFDerivWithinAt
  have hcv := lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure Plane)
    Metric.isOpen_ball.measurableSet hderiv hbij.injOn
  rw [hbij.image_eq] at hcv
  have hconst : (∫⁻ x in U, ENNReal.ofReal |(fderiv ℝ f x).det| ∂volume) =
      ∫⁻ x in U, ENNReal.ofReal (1 / 2) ∂volume := by
    apply setLIntegral_congr_fun Metric.isOpen_ball.measurableSet
    intro x hx
    show ENNReal.ofReal |(fderiv ℝ f x).det| = ENNReal.ofReal (1 / 2)
    rw [hdet x hx, abs_of_pos (by norm_num)]
  rw [hconst, setLIntegral_const] at hcv
  have hpos : volume U ≠ 0 := (Metric.measure_ball_pos volume (0 : Plane) one_pos).ne'
  have hfin : volume U ≠ ⊤ := measure_ball_lt_top.ne
  have h3 : ENNReal.ofReal (1 / 2) * volume U = 1 * volume U := by rw [one_mul]; exact hcv
  rw [ENNReal.mul_left_inj hpos hfin, ENNReal.ofReal_eq_one] at h3
  norm_num at h3
