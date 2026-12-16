import OMAStatements.S_mo_69641
import Mathlib

-- Problem: mo-69641
-- Upstream: https://mathoverflow.net/questions/69641
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_69641
open scoped Real ComplexConjugate
open MeasureTheory MeasureTheory.Measure AddCircle OMA.S_mo_69641

local instance period : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩
abbrev A := AddCircle (2 * π)
noncomputable abbrev μ : Measure A := haarAddCircle
noncomputable def shift (t : A) : A := (π : A) + (-2 : ℤ) • t

lemma preserving : MeasurePreserving shift μ μ :=
  (measurePreserving_add_left μ (π : A)).comp
    (measurePreserving_zsmul μ (show (-2 : ℤ) ≠ 0 by norm_num))

lemma mode (n : ℤ) (t : ℝ) :
    fourier n (t : A) = Complex.exp (n * (t : ℂ) * Complex.I) := by
  rw [fourier_coe_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

lemma shifted (n : ℤ) (t : A) :
    fourier n (shift t) = (-1 : ℂ) ^ n * fourier (-(2*n)) t := by
  have h : (toCircle (π : A) : ℂ) = -1 := by
    rw [← fourier_one, mode, Int.cast_one, one_mul, Complex.exp_pi_mul_I]
  rw [shift, fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul,
    toCircle_zsmul, Circle.coe_zpow, h, ← mul_smul, show n * (-2) = -(2*n) by ring,
    ← fourier_apply]

noncomputable def W (z : ℂ) : C(A, ℂ) := ⟨wave z, by unfold wave; fun_prop⟩

noncomputable def pair (x : ℂ) : Lp ℂ 2 μ →L[ℂ] ℂ :=
  (innerSL ℂ (ContinuousMap.toLp 2 μ ℂ (star (W x)))).comp
    (Lp.compMeasurePreservingₗᵢ ℂ shift preserving).toContinuousLinearMap

lemma eval_pair (x : ℂ) (f : C(A, ℂ)) :
    pair x (ContinuousMap.toLp 2 μ ℂ f) = ∫ t, f (shift t) * wave x t ∂μ := by
  let g := ContinuousMap.toLp 2 μ ℂ f
  change inner ℂ (ContinuousMap.toLp 2 μ ℂ (star (W x)))
    (Lp.compMeasurePreserving shift preserving g) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving g preserving,
    preserving.quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (star (W x))] with t ht hu hv
  change g (shift t) = f (shift t) at hu
  rw [RCLike.inner_apply', ht, Function.comp_apply, hu, hv]
  change conj (conj (wave x t)) * _ = _
  rw [starRingEnd_self_apply, mul_comm]

lemma eval_mode (x : ℂ) (n : ℤ) :
    pair x (fourierLp 2 n) = (-1 : ℂ) ^ n * besselI (2*n) x := by
  rw [fourierLp, eval_pair]
  unfold besselI fourierCoeff
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [shifted, mul_assoc, smul_eq_mul]

lemma product (x y : ℂ) (t : ℝ) :
    wave y (shift (t : A)) * wave x (t : A) =
      Complex.exp (x * (Real.cos t : ℂ) - y * (Real.cos (2*t) : ℂ)) := by
  unfold wave
  rw [← Complex.exp_add, shifted, shifted, mode, mode, mode, mode,
    Complex.ofReal_cos, Complex.ofReal_cos, Complex.cos, Complex.cos]
  congr 1
  norm_num
  ring_nf

lemma eval_wave (x y : ℂ) :
    pair x (ContinuousMap.toLp 2 μ ℂ (W y)) =
    ((1 / (2 * π) : ℝ) • ∫ t in (0 : ℝ)..2 * π,
        Complex.exp (x * (Real.cos t : ℂ) - y * (Real.cos (2 * t) : ℂ))) := by
  rw [eval_pair]
  have h := fourierCoeff_eq_intervalIntegral (fun t : A => wave y (shift t) * wave x t) 0 0
  unfold fourierCoeff at h
  simp only [neg_zero, fourier_zero, one_smul, zero_add, product] at h
  exact h

end OMA.Aux_mo_69641

open OMA.Aux_mo_69641 OMA.S_mo_69641

theorem OMA.solution : type_of% @OMA.S_mo_69641.main := by
  intro x y
  let : Fact (0 < (2 : ℝ) * Real.pi) := period
  have h := (hasSum_fourier_series_L2 (ContinuousMap.toLp 2 μ ℂ (W y))).map
    (pair x) (pair x).continuous
  rw [eval_wave] at h
  refine HasSum.congr_fun h ?_
  intro n
  rw [Function.comp_apply, map_smul, eval_mode, fourierCoeff_toLp, smul_eq_mul]
  change _ = fourierCoeff (wave y) n * _
  unfold besselI
  ring
