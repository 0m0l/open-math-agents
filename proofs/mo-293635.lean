import OMAStatements.S_mo_293635
import Mathlib.MeasureTheory.Function.L2Space

open OMA.S_mo_293635 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_293635.main := by
  intro Ω _ μ _ f hf hsq
  have hf₂ : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa only [ENNReal.ofReal_ofNat] using (memLp_two_iff_integrable_sq hf).2 hsq
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (memLp_const (1 : ℝ)) hf₂
  simpa only [norm_one, one_mul, Real.one_rpow, integral_const, smul_eq_mul, mul_one,
    Real.rpow_two, one_pow, Real.norm_eq_abs, sq_abs, Real.sqrt_eq_rpow] using h
