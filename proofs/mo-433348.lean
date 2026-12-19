import OMAStatements.S_mo_433348
import Mathlib

open MeasureTheory Filter Topology Complex ProbabilityTheory
open scoped NNReal

namespace OMA.P_mo_433348

/-- `(k+1) (e^{i t/(k+1)} - 1) → i t`. -/
theorem key_tendsto (t : ℝ) :
    Tendsto (fun k : ℕ => ((k : ℂ) + 1) * (cexp (((1 / ((k : ℝ) + 1)) * t : ℝ) * I) - 1))
      atTop (𝓝 ((t : ℂ) * I)) := by
  have hd : HasDerivAt (fun h : ℝ => cexp (((h * t : ℝ) : ℂ) * I)) ((t : ℂ) * I) 0 := by
    have h1 : HasDerivAt (fun h : ℝ => (((h * t : ℝ) : ℂ) * I)) ((t : ℂ) * I) 0 := by
      have := ((hasDerivAt_id (0:ℝ)).mul_const t).ofReal_comp.mul_const I
      simpa using this
    have := h1.cexp
    simpa using this
  have hs := hd.tendsto_slope_zero
  have hh : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun k => by simp; positivity
  have := hs.comp hh
  refine this.congr fun k => ?_
  simp only [Function.comp, zero_add, ofReal_zero, zero_mul, Complex.exp_zero, one_div,
    inv_inv, real_smul]
  push_cast
  ring_nf

theorem dirac_not (lam : ℝ≥0) (η : Measure ℝ) [IsProbabilityMeasure η]
    (h : ∀ z : ℝ, charFun (Measure.dirac (1:ℝ)) z =
      cexp (lam * ∫ x, (cexp (z * x * I) - 1) ∂η)) : False := by
  have h1 := h Real.pi
  have hint : ∫ x, (cexp (Real.pi * x * I) - 1) ∂η = charFun η Real.pi - 1 := by
    rw [integral_sub, charFun_apply_real]
    · simp
    · refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)
      have : (Real.pi : ℂ) * x * I = ((Real.pi * x : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    · exact integrable_const _
  have hl : charFun (Measure.dirac (1:ℝ)) Real.pi = -1 := by
    simp [charFun_dirac, Complex.exp_pi_mul_I]
  rw [hint, hl] at h1
  set ψ := charFun η Real.pi with hψ
  have hn : ‖ψ‖ ≤ 1 := norm_charFun_le_one _
  have hn2 : ψ.re ^ 2 + ψ.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm ψ
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg ψ]
  have hmod := congrArg norm h1
  rw [norm_neg, norm_one, norm_exp] at hmod
  have hre : ((lam : ℂ) * (ψ - 1)).re = 0 := by
    have := Real.exp_eq_one_iff _ |>.1 hmod.symm
    exact this
  simp only [mul_re, ofReal_re, sub_re, one_re, ofReal_im, sub_im, one_im, zero_mul,
    sub_zero,] at hre
  have hre' : (lam : ℝ) * (ψ.re - 1) = 0 := by
    simpa using hre
  rcases mul_eq_zero.1 hre' with h0 | h0
  · have : ((lam : ℂ)) = 0 := by exact_mod_cast h0
    rw [this, zero_mul, Complex.exp_zero] at h1
    norm_num at h1
  · have hr : ψ.re = 1 := by linarith
    have hi : ψ.im = 0 := by nlinarith
    have : ψ = 1 := Complex.ext (by simp [hr]) (by simp [hi])
    rw [this, sub_self, mul_zero, Complex.exp_zero] at h1
    norm_num at h1

end OMA.P_mo_433348

open OMA.P_mo_433348 in
theorem OMA.solution : type_of% @OMA.S_mo_433348.main := by
  let μ : ℕ → ProbabilityMeasure ℝ := fun k =>
    ⟨(Po(ℝ, ((k : ℝ≥0) + 1))).map (fun x => (1 / ((k : ℝ) + 1)) * x),
      Measure.isProbabilityMeasure_map (by fun_prop)⟩
  have hcf : ∀ k t, charFun (μ k : Measure ℝ) t =
      cexp ((((k : ℝ≥0) + 1 : ℝ≥0) : ℂ) * (cexp (((1 / ((k : ℝ) + 1)) * t : ℝ) * I) - 1)) := by
    intro k t
    show charFun ((Po(ℝ, ((k : ℝ≥0) + 1))).map (fun x => (1 / ((k : ℝ) + 1)) * x)) t = _
    rw [charFun_map_mul, charFun_map_cast_poissonMeasure]
  refine ⟨μ, ⟨Measure.dirac (1:ℝ), inferInstance⟩, ?_, ?_, ?_⟩
  · intro k
    refine ⟨(k : ℝ≥0) + 1, Measure.dirac (1 / ((k : ℝ) + 1)), inferInstance, fun z => ?_⟩
    rw [hcf, integral_dirac]
    congr 3
    push_cast
    ring_nf
  · refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
    simp only [hcf]
    show Tendsto _ atTop (𝓝 (charFun (Measure.dirac (1:ℝ)) t))
    have hlim : charFun (Measure.dirac (1:ℝ)) t = cexp ((t : ℂ) * I) := by simp [charFun_dirac]
    rw [hlim]
    refine (Complex.continuous_exp.tendsto _).comp ?_
    refine (key_tendsto t).congr fun k => ?_
    push_cast
    ring_nf
  · rintro ⟨lam, η, hη, h⟩
    exact dirac_not lam η h
