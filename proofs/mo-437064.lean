import OMAStatements.S_mo_437064
import Mathlib

open Set MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

theorem mo437064_real (v : ℝ≥0) (hv : v ≠ 0) (x d : ℝ) :
    gaussianPDFReal 0 v x * gaussianPDFReal 0 v (x + d) =
      gaussianPDFReal 0 (2 * v) d * gaussianPDFReal (-d / 2) (v / 2) x := by
  have hv0 : (0 : ℝ) < v := by positivity
  simp only [gaussianPDFReal, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat]
  have hpi := Real.pi_pos
  have e1 : (√(2 * π * v))⁻¹ * (√(2 * π * v))⁻¹ =
      (√(2 * π * (2 * v)))⁻¹ * (√(2 * π * (v / 2)))⁻¹ := by
    rw [← mul_inv, ← mul_inv, Real.mul_self_sqrt (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [show 2 * π * (2 * v) * (2 * π * (v / 2)) = (2 * π * v) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have e2 : rexp (-(x - 0) ^ 2 / (2 * v)) * rexp (-(x + d - 0) ^ 2 / (2 * v)) =
      rexp (-(d - 0) ^ 2 / (2 * (2 * v))) * rexp (-(x - -d / 2) ^ 2 / (2 * (v / 2))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  calc (√(2 * π * v))⁻¹ * rexp (-(x - 0) ^ 2 / (2 * v)) *
        ((√(2 * π * v))⁻¹ * rexp (-(x + d - 0) ^ 2 / (2 * v)))
      = ((√(2 * π * v))⁻¹ * (√(2 * π * v))⁻¹) *
          (rexp (-(x - 0) ^ 2 / (2 * v)) * rexp (-(x + d - 0) ^ 2 / (2 * v))) := by ring
    _ = _ := by rw [e1, e2]; ring

theorem mo437064_pdf (v : ℝ≥0) (hv : v ≠ 0) (x d : ℝ) :
    gaussianPDF 0 v x * gaussianPDF 0 v (x + d) =
      gaussianPDF 0 (2 * v) d * gaussianPDF (-d / 2) (v / 2) x := by
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), mo437064_real v hv]

theorem OMA.solution : type_of% @OMA.S_mo_437064.main := by
  intro v hv r d ν C f
  have hv2 : v / 2 ≠ 0 := by
    intro h; apply hv
    have := congrArg (fun t : ℝ≥0 => t * 2) h
    simpa using this
  have hcdf_mono : Monotone (OMA.S_mo_437064.cdf v) := fun a b hab => measure_mono (Iic_subset_Iic.mpr hab)
  have hf : Measurable f := by
    have : Measurable fun x : ℝ => OMA.S_mo_437064.cdf v (x + d) :=
      (hcdf_mono.comp (fun a b h => by simpa using h)).measurable
    exact this.pow_const r
  have hf1 : ∀ x, f x ≤ 1 := by
    intro x
    apply pow_le_one₀ bot_le
    unfold OMA.S_mo_437064.cdf
    exact prob_le_one
  have hν : ν = volume.withDensity (gaussianPDF (-d / 2) (v / 2)) :=
    gaussianReal_of_var_ne_zero _ hv2
  have hmain : OMA.S_mo_437064.convolution v r d = C * (∫⁻ x, f x ∂ν) := by
    unfold OMA.S_mo_437064.convolution
    rw [hν, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf,
      ← lintegral_const_mul _ ((measurable_gaussianPDF _ _).mul hf)]
    apply lintegral_congr
    intro x
    simp only [Pi.mul_apply, C, f]
    calc gaussianPDF 0 v x * (↑(r + 1) * gaussianPDF 0 v (x + d) * OMA.S_mo_437064.cdf v (x + d) ^ r)
        = ↑(r + 1) * (gaussianPDF 0 v x * gaussianPDF 0 v (x + d)) * OMA.S_mo_437064.cdf v (x + d) ^ r := by ring
      _ = _ := by rw [mo437064_pdf v hv]; ring
  refine ⟨hmain, fun S hS => ⟨?_, ?_⟩⟩
  · rw [hmain]
    exact mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral S f) bot_le
  · rw [hmain, ← lintegral_add_compl f hS, mul_add]
    gcongr
    calc ∫⁻ x in Sᶜ, f x ∂ν ≤ ∫⁻ _x in Sᶜ, 1 ∂ν := lintegral_mono hf1
      _ = ν Sᶜ := by rw [setLIntegral_const, one_mul]
