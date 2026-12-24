import OMAStatements.S_mo_513401
import Mathlib

open Complex MeasureTheory Set
open OMA.S_mo_513401

private lemma gamma_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos hz

private lemma cpow_two_conj (z : ℂ) :
    starRingEnd ℂ ((2 : ℂ) ^ z) = (2 : ℂ) ^ (starRingEnd ℂ z) := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.cpow_def_of_ne_zero (by norm_num),
    Complex.cpow_def_of_ne_zero (by norm_num), ← Complex.exp_conj, map_mul,
    ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2), Complex.conj_ofReal]

private lemma gr_symm_conj (s μ ν : ℂ) :
    grGammaRatio s (-μ) ν = grGammaRatio s μ ν ∧
    grGammaRatio s μ (-ν) = grGammaRatio s μ ν ∧
    grGammaRatio s ν μ = grGammaRatio s μ ν ∧
    starRingEnd ℂ (grGammaRatio s μ ν) =
      grGammaRatio (starRingEnd ℂ s) (starRingEnd ℂ μ) (starRingEnd ℂ ν) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold grGammaRatio
    rw [show (s + -μ + ν) / 2 = (s - μ + ν) / 2 by ring,
      show (s + -μ - ν) / 2 = (s - μ - ν) / 2 by ring,
      show (s - -μ + ν) / 2 = (s + μ + ν) / 2 by ring,
      show (s - -μ - ν) / 2 = (s + μ - ν) / 2 by ring]
    ring
  · unfold grGammaRatio
    rw [show (s + μ + -ν) / 2 = (s + μ - ν) / 2 by ring,
      show (s + μ - -ν) / 2 = (s + μ + ν) / 2 by ring,
      show (s - μ + -ν) / 2 = (s - μ - ν) / 2 by ring,
      show (s - μ - -ν) / 2 = (s - μ + ν) / 2 by ring]
    ring
  · unfold grGammaRatio
    rw [show (s + ν + μ) / 2 = (s + μ + ν) / 2 by ring,
      show (s + ν - μ) / 2 = (s - μ + ν) / 2 by ring,
      show (s - ν + μ) / 2 = (s + μ - ν) / 2 by ring,
      show (s - ν - μ) / 2 = (s - μ - ν) / 2 by ring]
    ring
  · unfold grGammaRatio
    simp only [map_mul, map_div₀, map_sub, map_ofNat, cpow_two_conj, ← Complex.Gamma_conj, map_add]

private lemma gr_half_eq {s : ℂ} (hs : 1 < s.re) :
    grGammaRatio s (1 / 2) (1 / 2) = (Real.pi : ℂ) * (2 : ℂ) ^ (-s) * Complex.Gamma (s - 1) := by
  unfold grGammaRatio
  have h1 : (s + 1 / 2 + 1 / 2) / 2 = s / 2 + 1 / 2 := by ring
  have h2 : (s + 1 / 2 - 1 / 2) / 2 = s / 2 := by ring
  have h3 : (s - 1 / 2 + 1 / 2) / 2 = s / 2 := by ring
  have h4 : (s - 1 / 2 - 1 / 2) / 2 = (s - 1) / 2 := by ring
  rw [h1, h2, h3, h4]
  have hdup1 := Complex.Gamma_mul_Gamma_add_half (s / 2)
  have hdup2 := Complex.Gamma_mul_Gamma_add_half ((s - 1) / 2)
  rw [show 2 * (s / 2) = s by ring] at hdup1
  rw [show (s - 1) / 2 + 1 / 2 = s / 2 by ring, show 2 * ((s - 1) / 2) = s - 1 by ring] at hdup2
  have hgs : Complex.Gamma s ≠ 0 := gamma_ne_zero_of_re_pos (by linarith)
  have hpi : ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  calc ((2 : ℂ) ^ (s - 3) / Complex.Gamma s) *
        Complex.Gamma (s / 2 + 1 / 2) * Complex.Gamma (s / 2) *
        Complex.Gamma (s / 2) * Complex.Gamma ((s - 1) / 2)
      = ((2 : ℂ) ^ (s - 3) / Complex.Gamma s) *
          (Complex.Gamma (s / 2) * Complex.Gamma (s / 2 + 1 / 2)) *
          (Complex.Gamma ((s - 1) / 2) * Complex.Gamma (s / 2)) := by ring
    _ = ((2 : ℂ) ^ (s - 3) / Complex.Gamma s) *
          (Complex.Gamma s * (2 : ℂ) ^ (1 - s) * ↑(Real.sqrt Real.pi)) *
          (Complex.Gamma (s - 1) * (2 : ℂ) ^ (1 - (s - 1)) * ↑(Real.sqrt Real.pi)) := by
          rw [hdup1, hdup2]
    _ = (↑(Real.sqrt Real.pi) * ↑(Real.sqrt Real.pi)) *
          ((2 : ℂ) ^ (s - 3) * (2 : ℂ) ^ (1 - s) * (2 : ℂ) ^ (1 - (s - 1))) *
          Complex.Gamma (s - 1) := by field_simp [hgs]
    _ = (Real.pi : ℂ) * (2 : ℂ) ^ (-s) * Complex.Gamma (s - 1) := by
          rw [hpi, ← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0),
            ← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
          congr 2; congr 1; ring

theorem OMA.solution : type_of% @OMA.S_mo_513401.main := by
  refine ⟨gr_symm_conj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- critical-line symmetry and reality at t = 0
    intro t r₁ r₂
    have hs := gr_symm_conj (1 / 2 + t * Complex.I) (r₁ * Complex.I) (r₂ * Complex.I)
    have h1 : ‖grGammaRatio (1 / 2 + t * Complex.I) (-r₁ * Complex.I) (r₂ * Complex.I)‖ =
        ‖grGammaRatio (1 / 2 + t * Complex.I) (r₁ * Complex.I) (r₂ * Complex.I)‖ := by
      rw [show (-r₁ : ℂ) * Complex.I = -(r₁ * Complex.I) by ring, hs.1]
    have h2 : ‖grGammaRatio (1 / 2 + t * Complex.I) (r₁ * Complex.I) (-r₂ * Complex.I)‖ =
        ‖grGammaRatio (1 / 2 + t * Complex.I) (r₁ * Complex.I) (r₂ * Complex.I)‖ := by
      rw [show (-r₂ : ℂ) * Complex.I = -(r₂ * Complex.I) by ring, hs.2.1]
    have h3 : ‖grGammaRatio (1 / 2 + t * Complex.I) (r₂ * Complex.I) (r₁ * Complex.I)‖ =
        ‖grGammaRatio (1 / 2 + t * Complex.I) (r₁ * Complex.I) (r₂ * Complex.I)‖ := by
      rw [hs.2.2.1]
    have hreal : (grGammaRatio (1 / 2) (r₁ * Complex.I) (r₂ * Complex.I)).im = 0 := by
      have hc := (gr_symm_conj (1 / 2) (r₁ * Complex.I) (r₂ * Complex.I)).2.2.2
      simp only [map_div₀, map_one, map_ofNat, map_mul, Complex.conj_ofReal, Complex.conj_I,
        mul_neg] at hc
      have heq : starRingEnd ℂ (grGammaRatio (1 / 2) (r₁ * Complex.I) (r₂ * Complex.I)) =
          grGammaRatio (1 / 2) (r₁ * Complex.I) (r₂ * Complex.I) := by
        rw [hc, (gr_symm_conj (1 / 2) (-(r₁ * Complex.I)) (r₂ * Complex.I)).2.1,
          (gr_symm_conj (1 / 2) (r₁ * Complex.I) (r₂ * Complex.I)).1]
      exact Complex.conj_eq_iff_im.mp heq
    exact ⟨h1, h2, h3, hreal⟩
  · -- holomorphicity & non-vanishing on |Re μ| + |Re ν| < Re s
    intro s μ ν hre
    have hμ : -|μ.re| ≤ μ.re ∧ μ.re ≤ |μ.re| := abs_le.mp le_rfl
    have hν : -|ν.re| ≤ ν.re ∧ ν.re ≤ |ν.re| := abs_le.mp le_rfl
    have hs_pos : 0 < s.re := by linarith [abs_nonneg μ.re, abs_nonneg ν.re]
    have hp1 : 0 < ((s + μ + ν) / 2).re := by simp; linarith [hμ.1, hν.1]
    have hp2 : 0 < ((s + μ - ν) / 2).re := by simp; linarith [hμ.1, hν.2]
    have hp3 : 0 < ((s - μ + ν) / 2).re := by simp; linarith [hμ.2, hν.1]
    have hp4 : 0 < ((s - μ - ν) / 2).re := by simp; linarith [hμ.2, hν.2]
    have hg0 : Complex.Gamma s ≠ 0 := gamma_ne_zero_of_re_pos hs_pos
    have hdiff_G : ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ Complex.Gamma w := fun w hw ↦
      Complex.differentiableAt_Gamma w fun m hm ↦ by
        have := congrArg Complex.re hm; simp at this; linarith
    have hdiff_pow : DifferentiableAt ℂ (fun z : ℂ ↦ (2 : ℂ) ^ (z - 3)) s :=
      (differentiableAt_id.sub (differentiableAt_const (3 : ℂ))).const_cpow (Or.inl (by norm_num : (2 : ℂ) ≠ 0))
    refine ⟨?_, ?_⟩
    · unfold grGammaRatio
      have hd0 : DifferentiableAt ℂ (fun z : ℂ ↦ (2 : ℂ) ^ (z - 3) / Complex.Gamma z) s :=
        hdiff_pow.div (hdiff_G s hs_pos) hg0
      have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma ((z + μ + ν) / 2)) s :=
        (hdiff_G _ hp1).comp s (((differentiableAt_id.add (differentiableAt_const μ)).add (differentiableAt_const ν)).div_const 2)
      have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma ((z + μ - ν) / 2)) s :=
        (hdiff_G _ hp2).comp s (((differentiableAt_id.add (differentiableAt_const μ)).sub (differentiableAt_const ν)).div_const 2)
      have hd3 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma ((z - μ + ν) / 2)) s :=
        (hdiff_G _ hp3).comp s (((differentiableAt_id.sub (differentiableAt_const μ)).add (differentiableAt_const ν)).div_const 2)
      have hd4 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma ((z - μ - ν) / 2)) s :=
        (hdiff_G _ hp4).comp s (((differentiableAt_id.sub (differentiableAt_const μ)).sub (differentiableAt_const ν)).div_const 2)
      exact (((hd0.mul hd1).mul hd2).mul hd3).mul hd4
    · unfold grGammaRatio
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (div_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))) hg0)
        (gamma_ne_zero_of_re_pos hp1)) (gamma_ne_zero_of_re_pos hp2))
        (gamma_ne_zero_of_re_pos hp3)) (gamma_ne_zero_of_re_pos hp4)
  · -- exact GR 6.576.4 integral at μ = ν = 1/2
    intro s hs
    have hgr := gr_half_eq hs
    refine ⟨hgr, ?_⟩
    rw [hgr]
    have hcongr : EqOn (fun x : ℝ ↦ ((besselKHalf x : ℂ) ^ 2) * (x : ℂ) ^ (s - 1))
        (fun x : ℝ ↦ ((Real.pi : ℂ) / 2) * (Complex.exp (-(2 * x : ℝ)) * (x : ℂ) ^ (s - 2))) (Ioi 0) := by
      intro x hx
      have hx_pos : 0 < x := hx
      have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
      have hsq : besselKHalf x ^ 2 = (Real.pi / (2 * x)) * Real.exp (-(2 * x)) := by
        unfold besselKHalf
        rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
        congr 2; ring
      have hsqC : (besselKHalf x : ℂ) ^ 2 =
          ((Real.pi : ℂ) / 2) * ((x : ℂ) ^ (-(1 : ℂ))) * Complex.exp (-(2 * x : ℝ)) := by
        rw [← Complex.ofReal_pow, hsq]
        simp only [Complex.cpow_neg_one]
        push_cast; field_simp [hx_ne]
      dsimp only
      rw [hsqC]
      have hpow : (x : ℂ) ^ (-(1 : ℂ)) * (x : ℂ) ^ (s - 1) = (x : ℂ) ^ (s - 2) := by
        rw [← Complex.cpow_add _ _ hx_ne]; congr 1; ring
      rw [show ((Real.pi : ℂ) / 2) * (x : ℂ) ^ (-(1 : ℂ)) * Complex.exp (-(2 * x : ℝ)) * (x : ℂ) ^ (s - 1) =
          ((Real.pi : ℂ) / 2) * (Complex.exp (-(2 * x : ℝ)) * ((x : ℂ) ^ (-(1 : ℂ)) * (x : ℂ) ^ (s - 1))) by ring, hpow]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
    have hscale : ∫ x in Ioi (0 : ℝ), Complex.exp (-(2 * x : ℝ)) * (x : ℂ) ^ (s - 2) =
        ((2 : ℂ) ^ (1 - s)) * ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * (u : ℂ) ^ ((s - 1) - 1) := by
      have hsub : EqOn (fun x : ℝ ↦ Complex.exp (-(2 * x : ℝ)) * (x : ℂ) ^ (s - 2))
          (fun x : ℝ ↦ (2 : ℂ) ^ (2 - s) * ((Real.exp (-(2 * x)) : ℂ) * ((2 * x : ℝ) : ℂ) ^ ((s - 1) - 1))) (Ioi 0) := by
        intro x hx
        have hx_pos : 0 < x := hx
        dsimp only
        rw [Complex.ofReal_exp, show (s - 1) - 1 = s - 2 by ring,
          show (2 * x : ℝ) = (2 : ℝ) * x by rfl,
          Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) hx_pos.le]
        simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
        have h2 : (2 : ℂ) ^ (2 - s) * (2 : ℂ) ^ (s - 2) = 1 := by
          rw [← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]; simp
        calc Complex.exp (-(2 * (x : ℂ))) * (x : ℂ) ^ (s - 2)
            = ((2 : ℂ) ^ (2 - s) * (2 : ℂ) ^ (s - 2)) * (Complex.exp (-(2 * (x : ℂ))) * (x : ℂ) ^ (s - 2)) := by
              rw [h2, one_mul]
          _ = (2 : ℂ) ^ (2 - s) * (Complex.exp (-(2 * (x : ℂ))) * ((2 : ℂ) ^ (s - 2) * (x : ℂ) ^ (s - 2))) := by
              ring
      rw [setIntegral_congr_fun measurableSet_Ioi hsub, integral_const_mul,
        MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * (u : ℂ) ^ ((s - 1) - 1)) 0 (by norm_num : (0 : ℝ) < 2)]
      simp only [mul_zero, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
      rw [← mul_assoc]
      congr 1
      rw [show (2 : ℂ)⁻¹ = (2 : ℂ) ^ (-(1 : ℂ)) by rw [Complex.cpow_neg_one], ← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
      congr 1; ring
    rw [hscale]
    have hg_eq : (∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * (u : ℂ) ^ ((s - 1) - 1)) = Complex.Gamma (s - 1) :=
      (Complex.Gamma_eq_integral (by simp; linarith)).symm
    rw [hg_eq, ← mul_assoc]
    congr 1
    rw [show (Real.pi : ℂ) / 2 * (2 : ℂ) ^ (1 - s) = (Real.pi : ℂ) * ((2 : ℂ) ^ (-(1 : ℂ)) * (2 : ℂ) ^ (1 - s)) by
      rw [Complex.cpow_neg_one, div_eq_mul_inv]; ring, ← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
    congr 2; ring
  · -- κ = 0 Whittaker-to-K-Bessel Mellin reduction
    intro f g s
    have hcongr : EqOn (fun x : ℝ ↦ whittakerZero f x * whittakerZero g x * (x : ℂ) ^ (s - 1))
        (fun x : ℝ ↦ ((2 : ℂ) ^ s / (Real.pi : ℂ)) *
          (f (x / 2) * g (x / 2) * ((x / 2 : ℝ) : ℂ) ^ s)) (Ioi 0) := by
      intro x hx
      have hx_pos : 0 < x := hx
      unfold whittakerZero
      have hsq : ((Real.sqrt (x / Real.pi) : ℝ) : ℂ) * ((Real.sqrt (x / Real.pi) : ℝ) : ℂ) =
          (x : ℂ) / (Real.pi : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
      have hpow : (x : ℂ) * (x : ℂ) ^ (s - 1) = (x : ℂ) ^ s := by
        rw [show (x : ℂ) * (x : ℂ) ^ (s - 1) = (x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ (s - 1) by rw [Complex.cpow_one],
          ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx_pos.ne')]
        congr 1; ring
      have h2x : (2 : ℂ) ^ s * ((x / 2 : ℝ) : ℂ) ^ s = (x : ℂ) ^ s := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          ← Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
        congr 1; push_cast; ring
      calc ((Real.sqrt (x / Real.pi) : ℝ) : ℂ) * f (x / 2) *
            (((Real.sqrt (x / Real.pi) : ℝ) : ℂ) * g (x / 2)) * (x : ℂ) ^ (s - 1)
          = (((Real.sqrt (x / Real.pi) : ℝ) : ℂ) * ((Real.sqrt (x / Real.pi) : ℝ) : ℂ)) *
            (f (x / 2) * g (x / 2) * (x : ℂ) ^ (s - 1)) := by ring
        _ = ((x : ℂ) * (x : ℂ) ^ (s - 1)) / (Real.pi : ℂ) * (f (x / 2) * g (x / 2)) := by
            rw [hsq]; ring
        _ = ((2 : ℂ) ^ s / (Real.pi : ℂ)) * (f (x / 2) * g (x / 2) * ((x / 2 : ℝ) : ℂ) ^ s) := by
            rw [hpow, ← h2x]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ f u * g u * (u : ℂ) ^ s) 0 (by norm_num : (0 : ℝ) < 2⁻¹)
    simp only [mul_zero, inv_inv, Complex.real_smul, Complex.ofReal_ofNat] at hcomp
    have hcomp' : ∫ x in Ioi (0 : ℝ), f (x / 2) * g (x / 2) * ((x / 2 : ℝ) : ℂ) ^ s =
        (2 : ℂ) * ∫ u in Ioi (0 : ℝ), f u * g u * (u : ℂ) ^ s := by
      simpa [div_eq_inv_mul] using hcomp
    rw [hcomp', ← mul_assoc]
    congr 1
    rw [show (2 : ℂ) ^ s / (Real.pi : ℂ) * 2 = ((2 : ℂ) ^ s * (2 : ℂ) ^ (1 : ℂ)) / (Real.pi : ℂ) by
      simp [div_eq_mul_inv]; ring, ← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
  · -- explicit W_{0, 1/2}(x) = exp(-x/2) giving Γ(s)
    intro s hs
    have hW : ∀ x : ℝ, 0 < x →
        whittakerZero (fun u ↦ (besselKHalf u : ℂ)) x = Complex.exp (-(x : ℂ) / 2) := by
      intro x hx
      unfold whittakerZero besselKHalf
      rw [← Complex.ofReal_mul, ← mul_assoc, ← Real.sqrt_mul (by positivity)]
      have h1 : x / Real.pi * (Real.pi / (2 * (x / 2))) = 1 := by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hx.ne', hpi]
      rw [h1, Real.sqrt_one, one_mul, Complex.ofReal_exp]
      congr 1; push_cast; ring
    refine ⟨hW, ?_⟩
    have hcongr : EqOn (fun x : ℝ ↦
        whittakerZero (fun u ↦ (besselKHalf u : ℂ)) x *
          whittakerZero (fun u ↦ (besselKHalf u : ℂ)) x * (x : ℂ) ^ (s - 1))
        (fun x : ℝ ↦ (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1)) (Ioi 0) := by
      intro x hx
      dsimp only
      rw [hW x hx, ← Complex.exp_add, show -(x : ℂ) / 2 + -(x : ℂ) / 2 = -(x : ℂ) by ring,
        Complex.ofReal_exp, Complex.ofReal_neg]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    exact (Complex.Gamma_eq_integral hs).symm
  · -- central special value grGammaRatio (1/2) 0 0
    unfold grGammaRatio
    have harg : ((1 / 2 : ℂ) + 0 + 0) / 2 = 1 / 4 := by norm_num
    rw [show (1 / 2 : ℂ) + 0 + 0 = 1 / 2 by ring,
      show (1 / 2 : ℂ) + 0 - 0 = 1 / 2 by ring,
      show (1 / 2 : ℂ) - 0 + 0 = 1 / 2 by ring,
      show (1 / 2 : ℂ) - 0 - 0 = 1 / 2 by ring,
      show (1 / 2 : ℂ) / 2 = 1 / 4 by norm_num,
      show (1 / 2 : ℂ) - 3 = -(5 / 2 : ℂ) by norm_num,
      Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    push_cast; ring
