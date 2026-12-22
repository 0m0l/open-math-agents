import OMAStatements.S_mo_122983
import Mathlib

open OMA.S_mo_122983 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_122983.main := by
  intro a ha
  obtain ⟨ha0, ha1⟩ := ha
  have hbound : ∀ x m : ℝ, x ∈ Set.Icc (0 : ℝ) 1 →
      klBern x m ≤ x * (-Real.log m) + (1 - x) * (-Real.log (1 - m)) := by
    intro x m hx
    obtain ⟨hx0, hx1⟩ := hx
    have key : ∀ y c : ℝ, 0 ≤ y → y ≤ 1 → y * Real.log (y / c) ≤ y * (-Real.log c) := by
      intro y c hy0 hy1
      rcases eq_or_lt_of_le hy0 with h | h
      · rw [← h]; simp
      rcases eq_or_ne c 0 with hc | hc
      · rw [hc]; simp
      apply mul_le_mul_of_nonneg_left _ hy0
      rw [Real.log_div h.ne' hc]
      have : Real.log y ≤ 0 := Real.log_nonpos hy0 hy1
      linarith
    unfold klBern
    have e1 := key x m hx0 hx1
    have e2 := key (1 - x) (1 - m) (by linarith) (by linarith)
    linarith
  refine ⟨?_, ?_⟩
  · -- attained by the Bernoulli(a) law
    let μ : Measure ℝ := ENNReal.ofReal (1 - a) • Measure.dirac 0 + ENNReal.ofReal a • Measure.dirac 1
    have hprob : IsProbabilityMeasure μ := by
      constructor
      simp only [μ, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by linarith) ha0]
      simp
    have hint : ∀ f : ℝ → ℝ, ∫ x, f x ∂μ = (1 - a) * f 0 + a * f 1 := by
      intro f
      have i0 : Integrable f (ENNReal.ofReal (1 - a) • Measure.dirac (0 : ℝ)) :=
        (integrable_dirac (by simp)).smul_measure (by simp)
      have i1 : Integrable f (ENNReal.ofReal a • Measure.dirac (1 : ℝ)) :=
        (integrable_dirac (by simp)).smul_measure (by simp)
      simp only [μ]
      rw [integral_add_measure i0 i1, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal ha0]
      simp
    have hmean : mean μ = a := by
      unfold mean; rw [hint (fun x => x)]; ring
    refine ⟨μ, ⟨hprob, ?_, hmean⟩, ?_⟩
    · simp only [μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      rw [Measure.dirac_apply, Measure.dirac_apply]
      simp
    · unfold mutualInfo
      rw [hmean, hint]
      unfold klBern Real.binEntropy
      simp only [zero_div, Real.log_zero, mul_zero, sub_zero, one_mul, zero_add, sub_self,
        add_zero, one_div]
      ring
  · rintro I ⟨μ, ⟨hprob, hsupp, hmean⟩, rfl⟩
    have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_iff]; exact hsupp
    have hxint : Integrable (fun x : ℝ => x) μ := by
      apply Integrable.of_bound (C := 1) continuous_id.aestronglyMeasurable
      filter_upwards [hae] with x hx
      show ‖x‖ ≤ 1
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2]
    have hnn : 0 ≤ Real.binEntropy a := Real.binEntropy_nonneg ha0 ha1
    unfold mutualInfo
    rw [hmean]
    have i1 : Integrable (fun x : ℝ => x * (-Real.log a)) μ := hxint.mul_const _
    have i0 : Integrable (fun x : ℝ => 1 - x) μ := (integrable_const 1).sub hxint
    have i2 : Integrable (fun x : ℝ => (1 - x) * (-Real.log (1 - a))) μ := i0.mul_const _
    by_cases hi : Integrable (fun x => klBern x a) μ
    · have hg : Integrable (fun x : ℝ => x * (-Real.log a) + (1 - x) * (-Real.log (1 - a))) μ := by
        apply Integrable.add
        · exact hxint.mul_const _
        · exact ((integrable_const 1).sub hxint).mul_const _
      calc ∫ x, klBern x a ∂μ ≤ ∫ x, (x * (-Real.log a) + (1 - x) * (-Real.log (1 - a))) ∂μ := by
            apply integral_mono_ae hi hg
            filter_upwards [hae] with x hx
            exact hbound x a hx
        _ = Real.binEntropy a := by
            rw [integral_add i1 i2, integral_mul_const, integral_mul_const,
              integral_sub (integrable_const 1) hxint]
            have : ∫ x, x ∂μ = a := hmean
            rw [this]
            simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
            unfold Real.binEntropy
            rw [Real.log_inv, Real.log_inv]
    · rw [integral_undef hi]; exact hnn
