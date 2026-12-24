import OMAStatements.S_mo_437064
open OMA.S_mo_437064
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace OMAAux_S_mo_437064
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
-- qualify: convolution
theorem main_aux : ∀ (v : ℝ≥0), v ≠ 0 → ∀ (r : ℕ) (d : ℝ),
    let ν := gaussianReal (-d / 2) (v / 2)
    let C := (r + 1 : ℕ) * gaussianPDF 0 (2 * v) d
    let f := fun x => cdf v (x + d) ^ r
    OMA.S_mo_437064.convolution v r d = C * (∫⁻ x, f x ∂ν) ∧
    ∀ S : Set ℝ, MeasurableSet S →
      C * (∫⁻ x in S, f x ∂ν) ≤ OMA.S_mo_437064.convolution v r d ∧
      OMA.S_mo_437064.convolution v r d ≤ C * (∫⁻ x in S, f x ∂ν) + C * ν Sᶜ  := by
  intro v hv r d ν C f
  have hv2 : v / 2 ≠ 0 := div_ne_zero hv two_ne_zero
  have hid : ∀ x : ℝ, gaussianPDF 0 v x * gaussianPDF 0 v (x + d)
      = gaussianPDF 0 (2 * v) d * gaussianPDF (-d / 2) (v / 2) x := by
    intro x
    have hvr : (0:ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
    unfold gaussianPDF
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    unfold gaussianPDFReal
    push_cast
    have hs : √(2 * Real.pi * v) * √(2 * Real.pi * v) = √(2 * Real.pi * (2 * v)) * √(2 * Real.pi * (v / 2)) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    rw [mul_mul_mul_comm, mul_mul_mul_comm (√(2 * Real.pi * (2 * v)))⁻¹, ← mul_inv, ← mul_inv, hs,
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    field_simp
    ring
  have hmono : Monotone (cdf v) := fun a b hab => measure_mono (Iic_subset_Iic.2 hab)
  have hfm : Measurable f := by
    have : Measurable fun x => cdf v (x + d) := hmono.measurable.comp (measurable_id.add_const d)
    exact this.pow_const r
  have hf1 : ∀ x, f x ≤ 1 := by
    intro x
    exact pow_le_one₀ zero_le prob_le_one
  have heq : OMA.S_mo_437064.convolution v r d = C * (∫⁻ x, f x ∂ν) := by
    have hν : ν = volume.withDensity (gaussianPDF (-d / 2) (v / 2)) := gaussianReal_of_var_ne_zero _ hv2
    rw [hν, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hfm]
    rw [← lintegral_const_mul C ((measurable_gaussianPDF _ _).mul hfm)]
    unfold OMA.S_mo_437064.convolution
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, C, f]
    calc gaussianPDF 0 v x * (((r + 1 : ℕ) : ℝ≥0∞) * gaussianPDF 0 v (x + d) * cdf v (x + d) ^ r)
        = ((r + 1 : ℕ) : ℝ≥0∞) * (gaussianPDF 0 v x * gaussianPDF 0 v (x + d)) * cdf v (x + d) ^ r := by ring
      _ = _ := by rw [hid]; ring
  refine ⟨heq, fun S hS => ?_⟩
  have hsplit := lintegral_add_compl (μ := ν) f hS
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact mul_le_mul_right (setLIntegral_le_lintegral S f) C
  · rw [heq, ← hsplit, mul_add]
    refine add_le_add le_rfl (mul_le_mul_right ?_ C)
    refine (lintegral_mono hf1).trans ?_
    simp
end OMAAux_S_mo_437064

theorem OMA.solution : type_of% @OMA.S_mo_437064.main := by exact @OMAAux_S_mo_437064.main_aux
