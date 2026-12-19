import OMAStatements.S_mo_330789
import Mathlib

open OMA.S_mo_330789 MeasureTheory Set

private theorem biff (u f : ℝ → ℝ) (hum : AEStronglyMeasurable u μ)
    (hu : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1) (_ : Density f) :
    Best u f ↔ ∀ᵐ x ∂μ, u x ≤ value u f := by
  refine ⟨fun h => ae_le_of_forall_setIntegral_le (by simpa using (integrable_const (1 : ℝ)).bdd_mul hum hu)
    (integrable_const _) fun s hs hfin => ?_, fun h g hg => ?_⟩
  · by_cases hz : μ s = 0
    · simp [Measure.restrict_eq_zero.2 hz]
    have hm : 0 < μ.real s := ENNReal.toReal_pos hz hfin.ne
    let g := s.indicator fun _ : ℝ => (μ.real s)⁻¹
    have hh := h g ⟨(integrable_const _).indicator hs, ae_of_all _ fun x => by by_cases hx : x ∈ s <;> simp [g, hx],
      by rw [integral_indicator hs, setIntegral_const]; exact mul_inv_cancel₀ hm.ne'⟩
    have he : value u g = (∫ x in s, u x ∂μ) / μ.real s := by
      rw [value, show (fun x => u x * g x) = s.indicator fun x => u x / μ.real s from
        funext fun x => by by_cases hx : x ∈ s <;> simp [g, hx, div_eq_mul_inv], integral_indicator hs, integral_div]
    rw [he, div_le_iff₀ hm] at hh; simpa [mul_comm] using hh
  · exact (integral_mono_ae (hg.1.bdd_mul hum hu) (hg.1.const_mul _)
      (by filter_upwards [h, hg.2.1] with x hx hx'; exact mul_le_mul_of_nonneg_right hx hx')).trans_eq
      (by rw [integral_const_mul, hg.2.2, mul_one])

theorem OMA.solution : type_of% @OMA.S_mo_330789.main := by
  refine ⟨biff, fun ⟨f, g, hf, hg, hbest, _⟩ => ?_⟩
  rw [show (fun x : ℝ => ∫ y, x * g y ∂μ) = id from funext fun x => by simp [integral_const_mul, hg.2.2]] at hbest
  have hmem := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
  have hbnd : ∀ᵐ x : ℝ ∂μ, ‖id x‖ ≤ 1 := by
    filter_upwards [hmem] with x hx; simpa [abs_of_pos hx.1] using hx.2.le
  have hle := (biff id f measurable_id.aestronglyMeasurable hbnd hf).1 hbest
  let m := value id f
  have hp : Integrable (fun x => x * f x) μ := hf.1.bdd_mul measurable_id.aestronglyMeasurable hbnd
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (by filter_upwards [hle, hf.2.1] with x hx hx'; exact sub_nonneg.2 (mul_le_mul_of_nonneg_right hx hx'))
    ((hf.1.const_mul m).sub hp)).1 (by change ∫ x, (m * f x - x * f x) ∂μ = 0; rw [integral_sub (hf.1.const_mul m) hp, integral_const_mul, hf.2.2, mul_one]; exact sub_self m)
  have hne : ∀ᵐ x : ℝ ∂μ, x ≠ m := by rw [ae_iff]; simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton (μ := μ) m
  have hf0 : f =ᵐ[μ] 0 := by
    filter_upwards [hz, hne] with x h0 hx
    exact (mul_eq_zero.1 (by dsimp at h0; linear_combination h0 : (m - x) * f x = 0)).resolve_left (sub_ne_zero.2 hx.symm)
  simpa [hf.2.2] using integral_congr_ae hf0
