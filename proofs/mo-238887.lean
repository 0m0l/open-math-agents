import OMAStatements.S_mo_238887

-- Apply the argument from https://mathoverflow.net/a/239163.

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal Real

open OMA.S_mo_238887
theorem OMA.solution : type_of% @OMA.S_mo_238887.main := by
  intro Y _ ν _ κ _ estimate he hd hi hh unconditional
  let H := fun y => differentialEntropy (κ y)
  let E := fun y => entropyBound (H y)
  let ofR := ENNReal.ofReal
  let G := fun p : Y × ℝ => ofR ((p.2 - estimate p.1) ^ 2)
  change ofR (entropyBound (∫ y, H y ∂ν)) ≤ ∫⁻ p, G p ∂(ν ⊗ₘ κ)
  have hG : Measurable G := by unfold G; fun_prop
  have cond : ∫⁻ y, ofR (E y) ∂ν ≤ ∫⁻ p, G p ∂(ν ⊗ₘ κ) := by
    rw [Measure.lintegral_compProd hG]
    apply lintegral_mono_ae
    filter_upwards [hd, hi] with y hy hy'
    exact unconditional (κ y) hy hy' (estimate y)
  by_cases hfin : (∫⁻ p, G p ∂(ν ⊗ₘ κ)) = ∞
  · simp [hfin]
  have efin := ne_top_of_le_ne_top hfin cond
  let C := 2 * π * exp 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hE (y : Y) : 0 ≤ E y := by
    change 0 ≤ C⁻¹ * exp (2 * H y)
    positivity
  have measurableE : AEMeasurable (fun y => ofR (E y)) ν := by
    change AEMeasurable (fun y => ofR (C⁻¹ * exp (2 * H y))) ν
    have : AEMeasurable H ν := hh.aemeasurable
    fun_prop
  have intE : Integrable E ν := by
    refine (integrable_toReal_of_lintegral_ne_top measurableE efin).congr ?_
    exact Eventually.of_forall fun y => ENNReal.toReal_ofReal (hE y)
  have intExp : Integrable (fun y => exp (2 * H y)) ν := by
    refine (intE.const_mul C).congr (Eventually.of_forall fun y => ?_)
    change C * (C⁻¹ * exp (2 * H y)) = exp (2 * H y)
    rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
  have jensen := convexOn_exp.map_integral_le continuous_exp.continuousOn
    isClosed_univ (Eventually.of_forall fun _ => trivial)
    (hh.const_mul 2) intExp
  rw [integral_const_mul] at jensen
  have bound : entropyBound (∫ y, H y ∂ν) ≤ ∫ y, E y ∂ν := by
    change C⁻¹ * exp (2 * ∫ y, H y ∂ν) ≤ ∫ y, C⁻¹ * exp (2 * H y) ∂ν
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left jensen (inv_nonneg.mpr hC.le)
  apply le_trans (ENNReal.ofReal_le_ofReal bound)
  rwa [ofReal_integral_eq_lintegral_ofReal intE (Eventually.of_forall hE)]

