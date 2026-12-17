import OMAStatements.S_mo_312372
import Mathlib

namespace MO312372

open Real Complex MeasureTheory Set

private lemma gauss2d (a b : ℝ) (ha : 0 < a) :
    ∫ z : ℂ, Real.exp (-a * ‖z‖ ^ 2 + b * z.re) =
      (π / a) * Real.exp (b ^ 2 / (4 * a)) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ℂ) (b := (a : ℂ))
    (by simpa using ha) (b : ℂ) (1 : ℂ)
  rw [Complex.finrank_real_complex] at h
  have hinner : ∀ z : ℂ, inner ℝ (1 : ℂ) z = z.re := by
    intro z; simp [Complex.inner]
  have e1 : (((∫ z : ℂ, Real.exp (-a * ‖z‖ ^ 2 + b * z.re)) : ℝ) : ℂ) =
      ∫ z : ℂ, Complex.exp (-(a : ℂ) * ‖z‖ ^ 2 + (b : ℂ) * inner ℝ (1 : ℂ) z) := by
    rw [← integral_complex_ofReal]
    congr 1; funext z
    rw [hinner, Complex.ofReal_exp]; push_cast; ring_nf
  have e2 : (((π / a) * Real.exp (b ^ 2 / (4 * a)) : ℝ) : ℂ) =
      (π / (a : ℂ)) ^ ((2 : ℕ) / 2 : ℂ) *
        Complex.exp ((b : ℂ) ^ 2 * ‖(1 : ℂ)‖ ^ 2 / (4 * (a : ℂ))) := by
    have : ((2 : ℕ) / 2 : ℂ) = 1 := by norm_num
    rw [this, Complex.cpow_one, norm_one,
      Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div]
    congr 2; push_cast; ring
  exact_mod_cast e1.trans (h.trans e2.symm)

private lemma integrable_gauss2d (a b : ℝ) (ha : 0 < a) :
    Integrable (fun z : ℂ => Real.exp (-a * ‖z‖ ^ 2 + b * z.re)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := (a : ℂ))
    (by simpa using ha) (b : ℂ) (1 : ℂ)).norm
  have hnorm : (fun z : ℂ => ‖Complex.exp (-(a : ℂ) * ‖z‖ ^ 2 + (b : ℂ) * inner ℝ (1 : ℂ) z)‖) =
      (fun z : ℂ => Real.exp (-a * ‖z‖ ^ 2 + b * z.re)) := by
    funext z
    have hinner : inner ℝ (1 : ℂ) z = z.re := by simp [Complex.inner]
    rw [hinner, Complex.norm_exp]
    congr 1
    have h1 : (-(a : ℂ) * (‖z‖ : ℂ) ^ 2 + (b : ℂ) * (z.re : ℂ)) =
        (((-a * ‖z‖ ^ 2 + b * z.re : ℝ) : ℂ)) := by push_cast; ring
    rw [h1, Complex.ofReal_re]
  rwa [hnorm] at h

private lemma intervalIntegral_cos_shift (c φ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.exp (c * Real.cos (θ + φ)) =
      ∫ θ in (0 : ℝ)..(2 * π), Real.exp (c * Real.cos θ) := by
  have hper : Function.Periodic (fun θ : ℝ => Real.exp (c * Real.cos θ)) (2 * π) := by
    intro θ; simp [Real.cos_add_two_pi]
  have h1 := hper.intervalIntegral_add_eq φ 0
  rw [zero_add] at h1
  rw [intervalIntegral.integral_comp_add_right (fun θ => Real.exp (c * Real.cos θ)) φ]
  simpa [add_comm] using h1

private lemma intervalIntegral_cos_Ioo (c : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.exp (c * Real.cos θ) =
      ∫ θ in Ioo (-π) π, Real.exp (c * Real.cos θ) := by
  have hper : Function.Periodic (fun θ : ℝ => Real.exp (c * Real.cos θ)) (2 * π) := by
    intro θ; simp [Real.cos_add_two_pi]
  have h1 := hper.intervalIntegral_add_eq (-π) 0
  rw [zero_add, show -π + 2 * π = π by ring] at h1
  rw [← h1, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma part4 (a b : ℝ) (ha : 0 < a) :
    (∫ R in Ioi (0 : ℝ), R * Real.exp (-a * R ^ 2) *
      ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), Real.exp (b * R * Real.cos θ))) =
      (2 * a)⁻¹ * Real.exp (b ^ 2 / (4 * a)) := by
  set F : ℂ → ℝ := fun z => Real.exp (-a * ‖z‖ ^ 2 + b * z.re)
  have hInt : Integrable F := integrable_gauss2d a b ha
  have h2d := Complex.integral_comp_polarCoord_symm F
  have hpol : ∀ p : ℝ × ℝ, 0 < p.1 →
      p.1 • F (Complex.polarCoord.symm p) =
        p.1 * Real.exp (-a * p.1 ^ 2) * Real.exp (b * p.1 * Real.cos p.2) := by
    intro p hp
    rw [smul_eq_mul]
    simp only [F, Complex.polarCoord_symm_apply]
    have hnorm : ‖(p.1 : ℂ) * (↑(Real.cos p.2) + ↑(Real.sin p.2) * Complex.I)‖ = p.1 := by
      have h1 : (↑(Real.cos p.2) + ↑(Real.sin p.2) * Complex.I : ℂ) = Complex.exp ((p.2 : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hre : ((p.1 : ℂ) * (↑(Real.cos p.2) + ↑(Real.sin p.2) * Complex.I)).re = p.1 * Real.cos p.2 := by
      rw [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hnorm, hre, Real.exp_add]
    ring
  have hIntProd' : IntegrableOn
      (fun p : ℝ × ℝ => p.1 * Real.exp (-a * p.1 ^ 2) * Real.exp (b * p.1 * Real.cos p.2))
      (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := by
    have hrad : IntegrableOn (fun R : ℝ => R * Real.exp (-a * R ^ 2 + |b| * R)) (Ioi (0 : ℝ)) := by
      have h1 : Integrable (fun R : ℝ => R * Real.exp (-a * R ^ 2 + |b| * R)) := by
        have h2 : Integrable (fun R : ℝ => R * Real.exp (-a * R ^ 2) * Real.exp (|b| * R)) := by
          have hg := integrable_rpow_mul_exp_neg_mul_sq ha (s := 1) (by norm_num)
          have hshift := (integrable_exp_neg_mul_sq ha).comp_sub_right (|b| / (2 * a))
          have hlin : Integrable (fun R : ℝ => (R - |b| / (2 * a)) * Real.exp (-a * (R - |b| / (2 * a)) ^ 2)) :=
            (integrable_mul_exp_neg_mul_sq ha).comp_sub_right (|b| / (2 * a))
          have hcomb := (hlin.add (hshift.const_mul (|b| / (2 * a)))).const_mul (Real.exp (|b| ^ 2 / (4 * a)))
          refine hcomb.congr (Filter.Eventually.of_forall fun R => ?_)
          have : Real.exp (|b| ^ 2 / (4 * a)) * Real.exp (-a * (R - |b| / (2 * a)) ^ 2) =
              Real.exp (-a * R ^ 2) * Real.exp (|b| * R) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [ha.ne']; ring
          calc Real.exp (|b| ^ 2 / (4 * a)) *
                ((R - |b| / (2 * a)) * Real.exp (-a * (R - |b| / (2 * a)) ^ 2) +
                  |b| / (2 * a) * Real.exp (-a * (R - |b| / (2 * a)) ^ 2))
              = R * (Real.exp (|b| ^ 2 / (4 * a)) * Real.exp (-a * (R - |b| / (2 * a)) ^ 2)) := by ring
            _ = R * Real.exp (-a * R ^ 2) * Real.exp (|b| * R) := by rw [this]; ring
        refine h2.congr (Filter.Eventually.of_forall fun R => ?_)
        dsimp only; rw [Real.exp_add]; ring
      exact h1.integrableOn
    have hprod : IntegrableOn (fun p : ℝ × ℝ => (p.1 * Real.exp (-a * p.1 ^ 2 + |b| * p.1)) * (1 : ℝ))
        (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := by
      have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-π) π) :=
        integrableOn_const (by simp [Real.volume_Ioo])
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hrad.mul_prod hconst
    refine hprod.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)).mpr (Filter.Eventually.of_forall fun p hp => ?_)
    have hR : 0 < p.1 := hp.1
    rw [Real.norm_of_nonneg (by positivity), mul_one, Real.exp_add, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    calc b * p.1 * Real.cos p.2 ≤ |b * p.1 * Real.cos p.2| := le_abs_self _
      _ = |b| * p.1 * |Real.cos p.2| := by rw [abs_mul, abs_mul, abs_of_pos hR]
      _ ≤ |b| * p.1 * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one p.2) (by positivity)
      _ = |b| * p.1 := mul_one _
  have hEq : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
        p.1 * Real.exp (-a * p.1 ^ 2) * Real.exp (b * p.1 * Real.cos p.2) =
      (π / a) * Real.exp (b ^ 2 / (4 * a)) := by
    rw [← setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun p hp => hpol p hp.1)]
    rw [← polarCoord_target, h2d, gauss2d a b ha]
  have hFub := MeasureTheory.setIntegral_prod
    (fun p : ℝ × ℝ => p.1 * Real.exp (-a * p.1 ^ 2) * Real.exp (b * p.1 * Real.cos p.2))
    (by simpa [Measure.volume_eq_prod] using hIntProd')
  rw [← Measure.volume_eq_prod] at hFub
  have hL : (∫ R in Ioi (0 : ℝ), R * Real.exp (-a * R ^ 2) *
        ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), Real.exp (b * R * Real.cos θ))) =
      (2 * π)⁻¹ * ∫ R in Ioi (0 : ℝ), ∫ θ in Ioo (-π) π,
        R * Real.exp (-a * R ^ 2) * Real.exp (b * R * Real.cos θ) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun R _ => ?_)
    rw [intervalIntegral_cos_Ioo, MeasureTheory.integral_const_mul]
    ring
  rw [hL, ← hFub, hEq]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, ha.ne']

private lemma inner_re_cos (Y : ℂ) (θ_c R θ : ℝ) :
    (Y * ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (-Complex.I * (θ_c : ℂ))).re =
      R * ‖Y‖ * Real.cos (θ + (Y * Complex.exp (-Complex.I * (θ_c : ℂ))).arg) := by
  set w : ℂ := Y * Complex.exp (-Complex.I * (θ_c : ℂ))
  have hw : ‖w‖ = ‖Y‖ := by
    simp only [w, norm_mul]
    rw [show -Complex.I * (θ_c : ℂ) = ((-θ_c : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hmul : Y * ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (-Complex.I * (θ_c : ℂ)) =
      (R : ℂ) * (w * Complex.exp ((θ : ℂ) * Complex.I)) := by
    simp only [w]; ring
  rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← hw]
  have h1 : w = (‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I) := (Complex.norm_mul_exp_arg_mul_I w).symm
  conv_lhs => rw [h1, mul_assoc, ← Complex.exp_add]
  rw [show (w.arg : ℂ) * Complex.I + (θ : ℂ) * Complex.I = ((θ + w.arg : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]
  ring

private lemma marginal_eval (sgn C₀ σ σ_A S₀ : ℝ) (N : ℕ) (Y : ℂ) (θ_c : ℝ)
    (hσ : 0 < σ) (hσA : 0 < σ_A)
    (ha : 0 < 1 / (2 * σ_A ^ 2) - sgn * (N : ℝ) / (2 * σ ^ 2)) :
    OMA.S_mo_312372.marginalLikelihood sgn C₀ σ σ_A S₀ N Y θ_c =
      (C₀ * Real.exp (sgn * S₀ / (2 * σ ^ 2)) / σ_A ^ 2) *
        ((2 * (1 / (2 * σ_A ^ 2) - sgn * (N : ℝ) / (2 * σ ^ 2)))⁻¹ *
          Real.exp ((-sgn * ‖Y‖ / σ ^ 2) ^ 2 / (4 * (1 / (2 * σ_A ^ 2) - sgn * (N : ℝ) / (2 * σ ^ 2))))) := by
  unfold OMA.S_mo_312372.marginalLikelihood OMA.S_mo_312372.quadZ
  set a : ℝ := 1 / (2 * σ_A ^ 2) - sgn * (N : ℝ) / (2 * σ ^ 2)
  set b : ℝ := -sgn * ‖Y‖ / σ ^ 2
  set K : ℝ := C₀ * Real.exp (sgn * S₀ / (2 * σ ^ 2)) / σ_A ^ 2
  have hcongr : ∀ R ∈ Ioi (0 : ℝ),
      (R / σ_A ^ 2) * Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) *
        ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
          C₀ * Real.exp (sgn * (1 / (2 * σ ^ 2)) *
            (S₀ - 2 * (Y * ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
                Complex.exp (-Complex.I * (θ_c : ℂ))).re +
              (N : ℝ) * ‖(R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2))) =
      K * (R * Real.exp (-a * R ^ 2) *
        ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), Real.exp (b * R * Real.cos θ))) := by
    intro R hR
    have hθ : ∀ θ : ℝ,
        C₀ * Real.exp (sgn * (1 / (2 * σ ^ 2)) *
          (S₀ - 2 * (Y * ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
              Complex.exp (-Complex.I * (θ_c : ℂ))).re +
            (N : ℝ) * ‖(R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2)) =
        (C₀ * Real.exp (sgn * S₀ / (2 * σ ^ 2)) * Real.exp (sgn * (N : ℝ) / (2 * σ ^ 2) * R ^ 2)) *
          Real.exp (b * R * Real.cos (θ + (Y * Complex.exp (-Complex.I * (θ_c : ℂ))).arg)) := by
      intro θ
      have hn : ‖(R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = R ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
      rw [hn, inner_re_cos]
      rw [show C₀ * Real.exp (sgn * S₀ / (2 * σ ^ 2)) * Real.exp (sgn * (N : ℝ) / (2 * σ ^ 2) * R ^ 2) *
            Real.exp (b * R * Real.cos (θ + (Y * Complex.exp (-Complex.I * (θ_c : ℂ))).arg)) =
          C₀ * (Real.exp (sgn * S₀ / (2 * σ ^ 2)) * (Real.exp (sgn * (N : ℝ) / (2 * σ ^ 2) * R ^ 2) *
            Real.exp (b * R * Real.cos (θ + (Y * Complex.exp (-Complex.I * (θ_c : ℂ))).arg)))) by ring,
        ← Real.exp_add, ← Real.exp_add]
      congr 2
      simp only [b]; ring
    simp_rw [hθ]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_cos_shift (b * R)]
    simp only [K, a]
    have hexp : Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) * Real.exp (sgn * (N : ℝ) / (2 * σ ^ 2) * R ^ 2) =
        Real.exp (-(1 / (2 * σ_A ^ 2) - sgn * (N : ℝ) / (2 * σ ^ 2)) * R ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (R / σ_A ^ 2) * Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) *
          ((2 * π)⁻¹ * (C₀ * Real.exp (sgn * S₀ / (2 * σ ^ 2)) *
            Real.exp (sgn * (N : ℝ) / (2 * σ ^ 2) * R ^ 2) *
            ∫ θ in (0 : ℝ)..(2 * π), Real.exp (b * R * Real.cos θ)))
        = (C₀ * Real.exp (sgn * S₀ / (2 * σ ^ 2)) / σ_A ^ 2) *
          (R * (Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) * Real.exp (sgn * (N : ℝ) / (2 * σ ^ 2) * R ^ 2)) *
            ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), Real.exp (b * R * Real.cos θ))) := by ring
      _ = _ := by rw [hexp]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    MeasureTheory.integral_const_mul, part4 a b ha]

private lemma intervalIntegral_exp_cos_ge (c : ℝ) :
    2 * π ≤ ∫ θ in (0 : ℝ)..(2 * π), Real.exp (c * Real.cos θ) := by
  have hcont : Continuous (fun θ : ℝ => Real.exp (c * Real.cos θ)) :=
    Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := π) (c := 2 * π)
    (hcont.intervalIntegrable (μ := volume) 0 π) (hcont.intervalIntegrable (μ := volume) π (2 * π))
  rw [← hsplit]
  have hshift : ∫ θ in π..(2 * π), Real.exp (c * Real.cos θ) =
      ∫ θ in (0 : ℝ)..π, Real.exp (-(c * Real.cos θ)) := by
    have h := intervalIntegral.integral_comp_add_right (fun θ => Real.exp (c * Real.cos θ)) π
      (a := (0 : ℝ)) (b := π)
    rw [zero_add, show π + π = 2 * π by ring] at h
    rw [← h]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    simp [Real.cos_add_pi]
  have hcont2 : Continuous (fun θ : ℝ => Real.exp (-(c * Real.cos θ))) := by fun_prop
  rw [hshift, ← intervalIntegral.integral_add (hcont.intervalIntegrable (μ := volume) 0 π)
    (hcont2.intervalIntegrable (μ := volume) 0 π)]
  have h2 : ∫ _ in (0 : ℝ)..π, (2 : ℝ) = 2 * π := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  rw [← h2]
  refine intervalIntegral.integral_mono_on (le_of_lt Real.pi_pos)
    (continuous_const.intervalIntegrable (μ := volume) 0 π)
    ((hcont.add hcont2).intervalIntegrable (μ := volume) 0 π)
    (fun θ _ => ?_)
  have h1 := Real.add_one_le_exp (c * Real.cos θ)
  have h2' := Real.add_one_le_exp (-(c * Real.cos θ))
  linarith

end MO312372

open Real MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_312372.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: sgn = -1
    intro C₀ σ σ_A S₀ N Y θ_c hσ hσA
    have ha : 0 < 1 / (2 * σ_A ^ 2) - (-1 : ℝ) * (N : ℝ) / (2 * σ ^ 2) := by
      have : 1 / (2 * σ_A ^ 2) - (-1 : ℝ) * (N : ℝ) / (2 * σ ^ 2) =
          1 / (2 * σ_A ^ 2) + (N : ℝ) / (2 * σ ^ 2) := by ring
      rw [this]; positivity
    rw [MO312372.marginal_eval (-1) C₀ σ σ_A S₀ N Y θ_c hσ hσA ha]
    have hden : (N : ℝ) * σ_A ^ 2 + σ ^ 2 ≠ 0 := by positivity
    have hσne : σ ≠ 0 := hσ.ne'
    have hσAne : σ_A ≠ 0 := hσA.ne'
    have hfrac : 1 / (2 * σ_A ^ 2) - (-1 : ℝ) * (N : ℝ) / (2 * σ ^ 2) =
        ((N : ℝ) * σ_A ^ 2 + σ ^ 2) / (2 * σ ^ 2 * σ_A ^ 2) := by
      field_simp [hσne, hσAne]; ring
    have h1 : (C₀ * Real.exp ((-1) * S₀ / (2 * σ ^ 2)) / σ_A ^ 2) *
        (2 * (1 / (2 * σ_A ^ 2) - (-1) * (N : ℝ) / (2 * σ ^ 2)))⁻¹ =
        C₀ * Real.exp (-S₀ / (2 * σ ^ 2)) * (σ ^ 2 / ((N : ℝ) * σ_A ^ 2 + σ ^ 2)) := by
      have hex : (-1 : ℝ) * S₀ / (2 * σ ^ 2) = -S₀ / (2 * σ ^ 2) := by ring
      rw [hex, hfrac]; field_simp [hden, hσne, hσAne]
    have h2 : (-(-1 : ℝ) * ‖Y‖ / σ ^ 2) ^ 2 /
        (4 * (1 / (2 * σ_A ^ 2) - (-1) * (N : ℝ) / (2 * σ ^ 2))) =
        σ_A ^ 2 / ((N : ℝ) * σ_A ^ 2 + σ ^ 2) / (2 * σ ^ 2) * ‖Y‖ ^ 2 := by
      rw [hfrac]; field_simp [hden, hσne, hσAne]; ring
    dsimp only
    rw [← mul_assoc, h1, h2]
  · -- Part 2: sgn = +1, N * σ_A^2 < σ^2
    intro C₀ σ σ_A S₀ N Y θ_c hσ hσA hlt
    have hden_pos : 0 < σ ^ 2 - (N : ℝ) * σ_A ^ 2 := sub_pos.mpr hlt
    have hfrac : 1 / (2 * σ_A ^ 2) - (1 : ℝ) * (N : ℝ) / (2 * σ ^ 2) =
        (σ ^ 2 - (N : ℝ) * σ_A ^ 2) / (2 * σ ^ 2 * σ_A ^ 2) := by
      field_simp [hσ.ne', hσA.ne']
    have ha : 0 < 1 / (2 * σ_A ^ 2) - (1 : ℝ) * (N : ℝ) / (2 * σ ^ 2) := by
      rw [hfrac]; positivity
    rw [MO312372.marginal_eval 1 C₀ σ σ_A S₀ N Y θ_c hσ hσA ha]
    have hden : σ ^ 2 - (N : ℝ) * σ_A ^ 2 ≠ 0 := hden_pos.ne'
    have hσne : σ ≠ 0 := hσ.ne'
    have hσAne : σ_A ≠ 0 := hσA.ne'
    have h1 : (C₀ * Real.exp ((1 : ℝ) * S₀ / (2 * σ ^ 2)) / σ_A ^ 2) *
        (2 * (1 / (2 * σ_A ^ 2) - (1 : ℝ) * (N : ℝ) / (2 * σ ^ 2)))⁻¹ =
        C₀ * Real.exp (S₀ / (2 * σ ^ 2)) * (σ ^ 2 / (σ ^ 2 - (N : ℝ) * σ_A ^ 2)) := by
      have hex : (1 : ℝ) * S₀ / (2 * σ ^ 2) = S₀ / (2 * σ ^ 2) := by ring
      rw [hex, hfrac]; field_simp [hden, hσne, hσAne]
    have h2 : (-(1 : ℝ) * ‖Y‖ / σ ^ 2) ^ 2 /
        (4 * (1 / (2 * σ_A ^ 2) - (1 : ℝ) * (N : ℝ) / (2 * σ ^ 2))) =
        σ_A ^ 2 / (σ ^ 2 - (N : ℝ) * σ_A ^ 2) / (2 * σ ^ 2) * ‖Y‖ ^ 2 := by
      rw [hfrac]; field_simp [hden, hσne, hσAne]; ring
    dsimp only
    rw [← mul_assoc, h1, h2]
  · -- Part 3: sgn = +1, σ^2 ≤ N * σ_A^2, C₀ ≠ 0 -> ¬ IntegrableOn
    intro C₀ σ σ_A S₀ N Y θ_c hσ hσA hC₀ hle hInt
    set c₀ : ℝ := |C₀| * Real.exp (S₀ / (2 * σ ^ 2)) / σ_A ^ 2
    have hc₀ : 0 < c₀ := by
      have : 0 < |C₀| := abs_pos.mpr hC₀
      positivity
    have hbound : ∀ R ∈ Set.Ioi (1 : ℝ), c₀ ≤ ‖(R / σ_A ^ 2) * Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) *
        ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
          C₀ * Real.exp (1 * (1 / (2 * σ ^ 2)) *
            OMA.S_mo_312372.quadZ S₀ N Y θ_c ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))‖ := by
      intro R hR
      have hR1 : 1 < R := hR
      have hRpos : 0 < R := by linarith
      unfold OMA.S_mo_312372.quadZ
      have hθ : ∀ θ : ℝ,
          C₀ * Real.exp (1 * (1 / (2 * σ ^ 2)) *
            (S₀ - 2 * (Y * ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
                Complex.exp (-Complex.I * (θ_c : ℂ))).re +
              (N : ℝ) * ‖(R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2)) =
          (C₀ * Real.exp (S₀ / (2 * σ ^ 2)) * Real.exp ((N : ℝ) * R ^ 2 / (2 * σ ^ 2))) *
            Real.exp ((-‖Y‖ / σ ^ 2) * R * Real.cos (θ + (Y * Complex.exp (-Complex.I * (θ_c : ℂ))).arg)) := by
        intro θ
        have hn : ‖(R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = R ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
        rw [hn, MO312372.inner_re_cos]
        rw [show C₀ * Real.exp (S₀ / (2 * σ ^ 2)) * Real.exp ((N : ℝ) * R ^ 2 / (2 * σ ^ 2)) *
              Real.exp ((-‖Y‖ / σ ^ 2) * R * Real.cos (θ + (Y * Complex.exp (-Complex.I * (θ_c : ℂ))).arg)) =
            C₀ * (Real.exp (S₀ / (2 * σ ^ 2)) * (Real.exp ((N : ℝ) * R ^ 2 / (2 * σ ^ 2)) *
              Real.exp ((-‖Y‖ / σ ^ 2) * R * Real.cos (θ + (Y * Complex.exp (-Complex.I * (θ_c : ℂ))).arg)))) by ring,
          ← Real.exp_add, ← Real.exp_add]
        congr 2; ring
      simp_rw [hθ]
      rw [intervalIntegral.integral_const_mul, MO312372.intervalIntegral_cos_shift ((-‖Y‖ / σ ^ 2) * R)]
      have hcos : 2 * π ≤ ∫ θ in (0 : ℝ)..(2 * π), Real.exp ((-‖Y‖ / σ ^ 2) * R * Real.cos θ) :=
        MO312372.intervalIntegral_exp_cos_ge _
      have hcos1 : 1 ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), Real.exp ((-‖Y‖ / σ ^ 2) * R * Real.cos θ) := by
        have h2pi : 0 < 2 * π := by positivity
        rw [← inv_mul_cancel₀ h2pi.ne']
        exact mul_le_mul_of_nonneg_left hcos (inv_nonneg.mpr h2pi.le)
      have hexp1 : 1 ≤ Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) * Real.exp ((N : ℝ) * R ^ 2 / (2 * σ ^ 2)) := by
        rw [← Real.exp_add]
        have hnn : 0 ≤ -R ^ 2 / (2 * σ_A ^ 2) + (N : ℝ) * R ^ 2 / (2 * σ ^ 2) := by
          have : -R ^ 2 / (2 * σ_A ^ 2) + (N : ℝ) * R ^ 2 / (2 * σ ^ 2) =
              R ^ 2 * ((N : ℝ) * σ_A ^ 2 - σ ^ 2) / (2 * σ ^ 2 * σ_A ^ 2) := by
            field_simp; ring
          rw [this]
          have hsub : 0 ≤ (N : ℝ) * σ_A ^ 2 - σ ^ 2 := sub_nonneg.mpr hle
          positivity
        exact Real.one_le_exp hnn
      rw [Real.norm_eq_abs]
      have hrew : (R / σ_A ^ 2) * Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) *
          ((2 * π)⁻¹ * (C₀ * Real.exp (S₀ / (2 * σ ^ 2)) * Real.exp ((N : ℝ) * R ^ 2 / (2 * σ ^ 2)) *
            ∫ θ in (0 : ℝ)..(2 * π), Real.exp ((-‖Y‖ / σ ^ 2) * R * Real.cos θ))) =
          (C₀ * Real.exp (S₀ / (2 * σ ^ 2)) / σ_A ^ 2) * R *
            (Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) * Real.exp ((N : ℝ) * R ^ 2 / (2 * σ ^ 2))) *
            ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), Real.exp ((-‖Y‖ / σ ^ 2) * R * Real.cos θ)) := by ring
      rw [hrew, abs_mul, abs_mul, abs_mul, abs_div, abs_mul,
        abs_of_pos (Real.exp_pos _), abs_of_pos (sq_pos_of_pos hσA),
        abs_of_pos hRpos, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)),
        abs_of_pos (by linarith : 0 < (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), Real.exp ((-‖Y‖ / σ ^ 2) * R * Real.cos θ))]
      have hprod : 1 ≤ R * (Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) * Real.exp ((N : ℝ) * R ^ 2 / (2 * σ ^ 2))) *
          ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), Real.exp ((-‖Y‖ / σ ^ 2) * R * Real.cos θ)) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hR1.le hexp1) hcos1
      calc c₀ = c₀ * 1 := (mul_one c₀).symm
        _ ≤ c₀ * (R * (Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) * Real.exp ((N : ℝ) * R ^ 2 / (2 * σ ^ 2))) *
            ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), Real.exp ((-‖Y‖ / σ ^ 2) * R * Real.cos θ))) :=
          mul_le_mul_of_nonneg_left hprod hc₀.le
        _ = _ := by simp only [c₀]; ring
    have hInt1 : IntegrableOn (fun _ : ℝ => c₀) (Set.Ioi (1 : ℝ)) := by
      have hsub := hInt.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
      exact hsub.norm.mono' (aestronglyMeasurable_const)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun R hR => by
          rw [Real.norm_of_nonneg hc₀.le]; exact hbound R hR))
    rw [integrableOn_const_iff] at hInt1
    rcases hInt1 with hc0 | hvol
    · exact hc₀.ne' (by simpa using hc0)
    · simp [Real.volume_Ioi] at hvol
  · -- Part 4: master radial-angular Gaussian identity
    exact MO312372.part4
