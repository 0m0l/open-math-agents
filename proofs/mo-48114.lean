import OMAStatements.S_mo_48114
open MeasureTheory ProbabilityTheory OMA.S_mo_48114
open scoped NNReal
private lemma moment (a b : ℝ≥0) (c : ℝ) : rectangleMoment a b c = c^2 * (a*b : ℝ≥0) := by
  have h := variance_id_gaussianReal (μ := 0) (v := a*b)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simp [integral_id_gaussianReal] at h
  simp [rectangleMoment, mul_pow, integral_const_mul, h]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48114.main) := by
  intro h
  have hh := h 1 1 2 one_pos one_pos (by norm_num)
  norm_num [_root_.moment] at hh
