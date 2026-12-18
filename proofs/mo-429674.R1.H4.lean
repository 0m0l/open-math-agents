import OMAReductions.R_mo_429674_R1
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

-- Step mo-429674.R1.H4: hypothesis H4 of reduction mo-429674.R1
-- Credit: @scipher888

namespace OMA_mo_429674_R1_H4

open MeasureTheory Filter Set Real
open scoped Topology

private lemma integrable_pow_mul_exp_neg_sq (k : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ k * Real.exp (-r ^ 2)) (Ioi 0) := by
  have h1 : IntegrableOn (fun r : ℝ => r ^ (k : ℝ) * Real.exp (-(1 : ℝ) * r ^ 2)) (Ioi 0) :=
    (integrable_rpow_mul_exp_neg_mul_sq one_pos (show (-1 : ℝ) < (k : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k])).integrableOn
  refine h1.congr_fun (fun r _ => ?_) measurableSet_Ioi
  simp [Real.rpow_natCast]

private lemma tendsto_pow_mul_exp_neg_sq_atTop (k : ℕ) :
    Tendsto (fun r : ℝ => -(r ^ k * Real.exp (-r ^ 2))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun r : ℝ => r ^ k * Real.exp (-r ^ 2)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun r : ℝ => (r ^ 2) ^ k * Real.exp (-(r ^ 2))) atTop (𝓝 0) :=
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_pow_atTop (show 2 ≠ 0 by decide))
    apply squeeze_zero'
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      exact mul_nonneg (pow_nonneg (by linarith) k) (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      have hle : r ≤ r ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hle k) (Real.exp_pos _).le
    · exact hexp
  simpa using h0.neg

private lemma integral_radial_moment (a : ℕ) :
    2 * ∫ r in Ioi (0 : ℝ), r ^ (2 * a + 1) * Real.exp (-r ^ 2) = (a.factorial : ℝ) := by
  induction a with
  | zero =>
    have hderiv : ∀ r ∈ Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ => -Real.exp (-x ^ 2)) (2 * r * Real.exp (-r ^ 2)) r := by
      intro r _
      have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2)) (-(2 * r ^ (2 - 1))) r :=
        (hasDerivAt_pow 2 r).fun_neg
      exact h1.exp.fun_neg.congr_deriv (by ring)
    have hlimInf : Tendsto (fun x : ℝ => -Real.exp (-x ^ 2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun x : ℝ => -x ^ 2) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (show 2 ≠ 0 by decide))
      simpa using (Real.tendsto_exp_atBot.comp hsq).neg
    have hint : IntegrableOn (fun r : ℝ => 2 * r * Real.exp (-r ^ 2)) (Ioi 0) :=
      ((integrable_pow_mul_exp_neg_sq 1).const_mul 2).congr (Eventually.of_forall fun r => by ring)
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlimInf
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, Real.exp_zero,
      sub_neg_eq_add, zero_add] at hval
    have heq : 2 * ∫ r in Ioi (0 : ℝ), r ^ (2 * 0 + 1) * Real.exp (-r ^ 2) =
        ∫ r in Ioi (0 : ℝ), 2 * r * Real.exp (-r ^ 2) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r _; ring
    rw [heq, hval]
    simp
  | succ a ih =>
    have hderiv : ∀ r ∈ Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ => -(x ^ (2 * a + 2) * Real.exp (-x ^ 2)))
          (2 * (r ^ (2 * (a + 1) + 1) * Real.exp (-r ^ 2)) -
            (2 * (a : ℝ) + 2) * (r ^ (2 * a + 1) * Real.exp (-r ^ 2))) r := by
      intro r _
      have hp : HasDerivAt (fun x : ℝ => x ^ (2 * a + 2))
          (((2 * a + 2 : ℕ) : ℝ) * r ^ (2 * a + 1)) r := by
        simpa [Nat.add_sub_cancel] using hasDerivAt_pow (2 * a + 2) r
      have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2)) (-(2 * r ^ (2 - 1))) r :=
        (hasDerivAt_pow 2 r).fun_neg
      refine (hp.mul h1.exp).fun_neg.congr_deriv ?_
      push_cast
      rw [show 2 * (a + 1) + 1 = (2 * a + 2) + 1 by omega, pow_succ]
      ring
    have hlimInf := tendsto_pow_mul_exp_neg_sq_atTop (2 * a + 2)
    have hint1 : IntegrableOn (fun r : ℝ => 2 * (r ^ (2 * (a + 1) + 1) * Real.exp (-r ^ 2))) (Ioi 0) :=
      (integrable_pow_mul_exp_neg_sq (2 * (a + 1) + 1)).const_mul 2
    have hint2 : IntegrableOn (fun r : ℝ => (2 * (a : ℝ) + 2) * (r ^ (2 * a + 1) * Real.exp (-r ^ 2))) (Ioi 0) :=
      (integrable_pow_mul_exp_neg_sq (2 * a + 1)).const_mul (2 * (a : ℝ) + 2)
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub hint2) hlimInf
    simp only [ne_eq, Nat.add_eq_zero_iff, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
      and_false, not_false_eq_true, zero_pow, zero_mul, neg_zero, sub_self] at hval
    rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul] at hval
    have hstep : 2 * ∫ r in Ioi (0 : ℝ), r ^ (2 * (a + 1) + 1) * Real.exp (-r ^ 2) =
        ((a : ℝ) + 1) * (2 * ∫ r in Ioi (0 : ℝ), r ^ (2 * a + 1) * Real.exp (-r ^ 2)) := by
      linarith
    rw [hstep, ih, Nat.factorial_succ]
    push_cast; ring

private lemma integral_diag_real (a : ℕ) :
    ∫ z : ℂ, Real.exp (-‖z‖ ^ 2) * ‖z‖ ^ (2 * a) = Real.pi * (a.factorial : ℝ) := by
  have h1 : ∫ z : ℂ, Real.exp (-‖z‖ ^ 2) * ‖z‖ ^ (2 * a) =
      ∫ p : ℝ × ℝ, Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * (p.1 ^ 2 + p.2 ^ 2) ^ a := by
    have hmp := Complex.volume_preserving_equiv_real_prod
    rw [← hmp.integral_comp Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * (p.1 ^ 2 + p.2 ^ 2) ^ a)]
    congr 1; ext z
    have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hpow : ‖z‖ ^ (2 * a) = (z.re ^ 2 + z.im ^ 2) ^ a := by
      rw [pow_mul, hnorm]
    simp [Complex.measurableEquivRealProd_apply, hnorm, hpow]
  rw [h1, ← integral_comp_polarCoord_symm]
  have hcongr : ∀ p ∈ polarCoord.target,
      p.1 • (Real.exp (-((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)) *
        ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) ^ a) =
      (p.1 ^ (2 * a + 1) * Real.exp (-p.1 ^ 2)) * (1 : ℝ) := by
    intro p _
    simp only [polarCoord_symm_apply, smul_eq_mul, mul_one]
    have htrig : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      have := Real.cos_sq_add_sin_sq p.2
      calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
          = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 * 1 := by rw [this]
        _ = p.1 ^ 2 := mul_one _
    rw [htrig, ← pow_mul, pow_succ]
    ring
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
    polarCoord_target, Measure.volume_eq_prod,
    setIntegral_prod_mul (f := fun r : ℝ => r ^ (2 * a + 1) * Real.exp (-r ^ 2)) (g := fun _ : ℝ => (1 : ℝ))]
  have htheta : ∫ _θ in Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  rw [htheta]
  have hrad := integral_radial_moment a
  calc (∫ x in Ioi (0 : ℝ), x ^ (2 * a + 1) * Real.exp (-x ^ 2)) * (2 * Real.pi)
      = Real.pi * (2 * ∫ x in Ioi (0 : ℝ), x ^ (2 * a + 1) * Real.exp (-x ^ 2)) := by ring
    _ = Real.pi * (a.factorial : ℝ) := by rw [hrad]

end OMA_mo_429674_R1_H4

open MeasureTheory OMA_mo_429674_R1_H4

theorem OMA.solution : OMA.R_mo_429674_R1.H4 := by
  intro a b
  split_ifs with hab
  · subst hab
    have hcongr : (fun z : ℂ => (Real.exp (-‖z‖ ^ 2) : ℂ) * (z ^ a * star z ^ a)) =
        fun z : ℂ => ((Real.exp (-‖z‖ ^ 2) * ‖z‖ ^ (2 * a) : ℝ) : ℂ) := by
      ext z
      have hmul : z ^ a * star z ^ a = ((‖z‖ ^ (2 * a) : ℝ) : ℂ) := by
        rw [← mul_pow, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm]
        push_cast; rw [pow_mul]
      rw [hmul]
      push_cast; rfl
    rw [hcongr, integral_complex_ofReal, integral_diag_real a]
    push_cast; rfl
  · let θ : ℝ := Real.pi / ((a : ℝ) - (b : ℝ))
    let u : ℂ := Complex.exp (θ * Complex.I)
    have hab_real : (a : ℝ) - (b : ℝ) ≠ 0 := by
      intro h; apply hab
      exact_mod_cast sub_eq_zero.mp h
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      simp [Complex.norm_exp_ofReal_mul_I]
    have hu_phase : u ^ a * star u ^ b = -1 := by
      dsimp [u]
      rw [← Complex.exp_nat_mul, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_add]
      have hconj : (starRingEnd ℂ) ((θ : ℂ) * Complex.I) = -(θ : ℂ) * Complex.I := by
        simp [Complex.conj_ofReal]
      rw [hconj]
      have hexp : (a : ℂ) * ((θ : ℂ) * Complex.I) + (b : ℂ) * (-(θ : ℂ) * Complex.I) =
          (Real.pi : ℂ) * Complex.I := by
        dsimp [θ]
        have hab_c : (a : ℂ) - (b : ℂ) ≠ 0 := by exact_mod_cast hab_real
        push_cast
        field_simp
        ring
      rw [hexp, Complex.exp_pi_mul_I]
    let rot : ℂ ≃ₗᵢ[ℝ] ℂ :=
      { toFun := fun z => u * z
        invFun := fun z => star u * z
        map_add' := fun x y => mul_add u x y
        map_smul' := fun r x => by simp [Complex.real_smul]; ring
        left_inv := fun z => by
          dsimp only
          rw [← mul_assoc, Complex.star_def, Complex.conj_mul', hu_norm]; simp
        right_inv := fun z => by
          dsimp only
          rw [← mul_assoc, Complex.star_def, Complex.mul_conj', hu_norm]; simp
        norm_map' := fun z => by change ‖u * z‖ = ‖z‖; rw [norm_mul, hu_norm, one_mul] }
    have hmp : MeasurePreserving rot volume volume := rot.measurePreserving
    have hrot : ∫ z : ℂ, (Real.exp (-‖z‖ ^ 2) : ℂ) * (z ^ a * star z ^ b) =
        ∫ z : ℂ, (Real.exp (-‖rot z‖ ^ 2) : ℂ) * ((rot z) ^ a * star (rot z) ^ b) :=
      (hmp.integral_comp rot.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun z : ℂ => (Real.exp (-‖z‖ ^ 2) : ℂ) * (z ^ a * star z ^ b))).symm
    have hneg : ∫ z : ℂ, (Real.exp (-‖rot z‖ ^ 2) : ℂ) * ((rot z) ^ a * star (rot z) ^ b) =
        -(∫ z : ℂ, (Real.exp (-‖z‖ ^ 2) : ℂ) * (z ^ a * star z ^ b)) := by
      rw [← integral_neg]
      congr 1; ext z
      have hn : ‖rot z‖ = ‖z‖ := rot.norm_map z
      have hterm : (rot z) ^ a * star (rot z) ^ b = -(z ^ a * star z ^ b) := by
        change (u * z) ^ a * star (u * z) ^ b = -(z ^ a * star z ^ b)
        rw [mul_pow, star_mul', mul_pow]
        calc u ^ a * z ^ a * (star u ^ b * star z ^ b)
            = (u ^ a * star u ^ b) * (z ^ a * star z ^ b) := by ring
          _ = (-1) * (z ^ a * star z ^ b) := by rw [hu_phase]
          _ = -(z ^ a * star z ^ b) := by ring
      rw [hn, hterm]; ring
    have heq : ∫ z : ℂ, (Real.exp (-‖z‖ ^ 2) : ℂ) * (z ^ a * star z ^ b) =
        -(∫ z : ℂ, (Real.exp (-‖z‖ ^ 2) : ℂ) * (z ^ a * star z ^ b)) := hrot.trans hneg
    have h2 : (2 : ℂ) * ∫ z : ℂ, (Real.exp (-‖z‖ ^ 2) : ℂ) * (z ^ a * star z ^ b) = 0 := by
      linear_combination heq
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
