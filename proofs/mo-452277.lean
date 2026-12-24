import OMAStatements.S_mo_452277
import Mathlib

namespace MO452277Proof

open MeasureTheory Set

private lemma sin_pi_mul_ne_zero {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) :
    Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
  intro h
  rw [Complex.sin_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hzk : z = (k : ℂ) := by
    apply mul_left_cancel₀ hpi
    rw [hk, mul_comm]
  have hre : z.re = (k : ℝ) := by
    rw [hzk]
    simp
  rw [hre] at h0 h1
  have hk0 : (0 : ℤ) < k := Int.cast_pos.mp h0
  have hk1 : k < (1 : ℤ) := Int.cast_lt.mp (by simpa using h1)
  omega

private lemma ofReal_cpow_mul_ofReal_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℂ) :
    ((a * b : ℝ) : ℂ) ^ w = (a : ℂ) ^ w * (b : ℂ) ^ w := by
  rw [Complex.ofReal_mul]
  exact Complex.mul_cpow_ofReal_nonneg ha.le hb.le w

private lemma ofReal_cpow_inv_of_pos {a : ℝ} (ha : 0 < a) (w : ℂ) :
    ((a⁻¹ : ℝ) : ℂ) ^ w = (a : ℂ) ^ (-w) := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hmul : ((a⁻¹ : ℝ) : ℂ) ^ w * (a : ℂ) ^ w = 1 := by
    rw [← ofReal_cpow_mul_ofReal_pos (inv_pos.mpr ha) ha, inv_mul_cancel₀ ha.ne',
      Complex.ofReal_one, Complex.one_cpow]
  have h2 : (a : ℂ) ^ (-w) * (a : ℂ) ^ w = 1 := by
    rw [← Complex.cpow_add _ _ ha0, neg_add_cancel, Complex.cpow_zero]
  have hne : (a : ℂ) ^ w ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h2
    exact zero_ne_one h2
  exact mul_right_cancel₀ hne (hmul.trans h2.symm)

private lemma ofReal_cpow_div_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℂ) :
    ((a / b : ℝ) : ℂ) ^ w = (a : ℂ) ^ w * (b : ℂ) ^ (-w) := by
  rw [div_eq_mul_inv, ofReal_cpow_mul_ofReal_pos ha (inv_pos.mpr hb), ofReal_cpow_inv_of_pos hb]

private lemma ofReal_cpow_neg_one (a : ℝ) :
    (a : ℂ) ^ (-1 : ℂ) = ((a⁻¹ : ℝ) : ℂ) := by
  rw [Complex.cpow_neg_one, Complex.ofReal_inv]

private lemma integral_ofReal_complex {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) :
    (∫ x, (f x : ℂ) ∂μ) = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal (𝕜 := ℂ)

private lemma schwinger_1d {A : ℝ} (hA : 0 < A) {w : ℂ} (hw : w.re < 1) :
    (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-w) * (Real.exp (-(t * A)) : ℂ)) =
      (A : ℂ) ^ (w - 1) * Complex.Gamma (1 - w) := by
  have h1w : 0 < (1 - w).re := by simp [hw]
  have hG : Complex.Gamma (1 - w) =
      ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-w) := by
    rw [Complex.Gamma_eq_integral h1w]
    unfold Complex.GammaIntegral
    congr 1
    ext u
    congr 2
    ring
  have hcomp := integral_comp_mul_left_Ioi
    (fun u : ℝ => (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-w)) (0 : ℝ) hA
  rw [mul_zero] at hcomp
  have hcomp' :
      (∫ t in Ioi (0 : ℝ), (Real.exp (-(A * t)) : ℂ) * ((A * t : ℝ) : ℂ) ^ (-w)) =
        (A : ℂ) ^ (-w) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-w) * (Real.exp (-(t * A)) : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    rw [ofReal_cpow_mul_ofReal_pos hA ht, mul_comm A t]
    ring
  rw [hcomp', ← hG] at hcomp
  have hA0 : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  have hsmul : A⁻¹ • Complex.Gamma (1 - w) = (A : ℂ) ^ (-1 : ℂ) * Complex.Gamma (1 - w) := by
    rw [Complex.real_smul, ofReal_cpow_neg_one]
  rw [hsmul] at hcomp
  have hmul := congrArg (fun z : ℂ => (A : ℂ) ^ w * z) hcomp
  rw [← mul_assoc, ← Complex.cpow_add _ _ hA0, add_neg_cancel, Complex.cpow_zero, one_mul,
    ← mul_assoc, ← Complex.cpow_add _ _ hA0] at hmul
  rw [hmul]
  have hexp : w + -1 = w - 1 := by ring
  rw [hexp]

private lemma real_schwinger_1d_integrable {A : ℝ} (hA : 0 < A) {a : ℝ} (ha : a < 1) :
    IntegrableOn (fun t : ℝ => t ^ (-a) * Real.exp (-(t * A))) (Ioi 0) volume := by
  have h1a : 0 < (1 - (a : ℂ)).re := by simp [ha]
  have hconv := Complex.GammaIntegral_convergent h1a
  have hnorm : IntegrableOn (fun u : ℝ => u ^ (-a) * Real.exp (-u)) (Ioi 0) volume := by
    refine IntegrableOn.congr_fun (hconv.norm) (fun u hu => ?_) measurableSet_Ioi
    simp only [mem_Ioi] at hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Complex.norm_cpow_eq_rpow_re_of_pos hu]
    have hre : ((1 - (a : ℂ)) - 1).re = -a := by simp
    rw [hre, mul_comm]
  have hcomp : IntegrableOn (fun t : ℝ => (A * t) ^ (-a) * Real.exp (-(A * t))) (Ioi 0) volume :=
    (integrableOn_Ioi_comp_mul_left_iff
      (f := fun u : ℝ => u ^ (-a) * Real.exp (-u)) (c := (0 : ℝ)) hA).2
      (by simpa [mul_zero] using hnorm)
  have hmul : IntegrableOn (fun t : ℝ => A ^ a * ((A * t) ^ (-a) * Real.exp (-(A * t))))
      (Ioi 0) volume := hcomp.const_mul (A ^ a)
  refine IntegrableOn.congr_fun hmul (fun t ht => ?_) measurableSet_Ioi
  simp only [mem_Ioi] at ht
  rw [Real.mul_rpow hA.le ht.le, mul_comm A t, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hA,
    add_neg_cancel, Real.rpow_zero, one_mul]

private lemma lintegral_schwinger_1d {A : ℝ} (hA : 0 < A) {a : ℝ} (ha : a < 1) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-a) * Real.exp (-(t * A)))) =
      ENNReal.ofReal (A ^ (a - 1) * Real.Gamma (1 - a)) := by
  have hint := real_schwinger_1d_integrable hA ha
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ => t ^ (-a) * Real.exp (-(t * A)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  have hC := schwinger_1d hA (w := (a : ℂ)) (by simpa using ha)
  have hLHS :
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-(a : ℂ)) * (Real.exp (-(t * A)) : ℂ)) =
        ((∫ t in Ioi (0 : ℝ), t ^ (-a) * Real.exp (-(t * A)) : ℝ) : ℂ) := by
    rw [← integral_ofReal_complex]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow ht.le, Complex.ofReal_mul]
  have hRHS :
      (A : ℂ) ^ ((a : ℂ) - 1) * Complex.Gamma (1 - (a : ℂ)) =
        ((A ^ (a - 1) * Real.Gamma (1 - a) : ℝ) : ℂ) := by
    have h1 : (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) := by push_cast; ring
    have h2 : (1 : ℂ) - (a : ℂ) = ((1 - a : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, ← Complex.ofReal_cpow hA.le, Complex.Gamma_ofReal, Complex.ofReal_mul]
  rw [hLHS, hRHS] at hC
  exact Complex.ofReal_injective hC

private lemma quad_complete_square (t s x y : ℝ) (hts : t + s ≠ 0) :
    t * (x ^ 2 + y ^ 2) + s * ((1 - x) ^ 2 + y ^ 2) =
      (t + s) * (x - s / (t + s)) ^ 2 + (t + s) * y ^ 2 + t * s / (t + s) := by
  field_simp [hts]
  ring

private lemma gaussian_2d_integrable {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    Integrable (fun p : ℝ × ℝ =>
      Real.exp (-(t * (p.1 ^ 2 + p.2 ^ 2) + s * ((1 - p.1) ^ 2 + p.2 ^ 2)))) := by
  have hts : 0 < t + s := add_pos ht hs
  have hx : Integrable (fun x : ℝ => Real.exp (-(t + s) * (x - s / (t + s)) ^ 2)) :=
    (integrable_exp_neg_mul_sq hts).comp_sub_right (s / (t + s))
  have hy : Integrable (fun y : ℝ => Real.exp (-(t + s) * y ^ 2)) :=
    integrable_exp_neg_mul_sq hts
  have hprod : Integrable (fun p : ℝ × ℝ =>
      Real.exp (-(t * s / (t + s))) *
        (Real.exp (-(t + s) * (p.1 - s / (t + s)) ^ 2) * Real.exp (-(t + s) * p.2 ^ 2))) := by
    rw [Measure.volume_eq_prod]
    exact (hx.mul_prod hy).const_mul _
  refine hprod.congr (ae_of_all _ fun p => ?_)
  dsimp only
  rw [quad_complete_square t s p.1 p.2 hts.ne']
  have : -((t + s) * (p.1 - s / (t + s)) ^ 2 + (t + s) * p.2 ^ 2 + t * s / (t + s)) =
      -(t * s / (t + s)) + (-(t + s) * (p.1 - s / (t + s)) ^ 2 + -(t + s) * p.2 ^ 2) := by ring
  rw [this, Real.exp_add, Real.exp_add]

private lemma gaussian_2d_real {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    (∫ p : ℝ × ℝ,
        Real.exp (-(t * (p.1 ^ 2 + p.2 ^ 2) + s * ((1 - p.1) ^ 2 + p.2 ^ 2)))) =
      (Real.pi / (t + s)) * Real.exp (-(t * s / (t + s))) := by
  have hts : 0 < t + s := add_pos ht hs
  have heq : (fun p : ℝ × ℝ =>
        Real.exp (-(t * (p.1 ^ 2 + p.2 ^ 2) + s * ((1 - p.1) ^ 2 + p.2 ^ 2)))) =
      (fun p : ℝ × ℝ =>
        Real.exp (-(t * s / (t + s))) *
          (Real.exp (-(t + s) * (p.1 - s / (t + s)) ^ 2) * Real.exp (-(t + s) * p.2 ^ 2))) := by
    ext p
    rw [quad_complete_square t s p.1 p.2 hts.ne']
    have : -((t + s) * (p.1 - s / (t + s)) ^ 2 + (t + s) * p.2 ^ 2 + t * s / (t + s)) =
        -(t * s / (t + s)) + (-(t + s) * (p.1 - s / (t + s)) ^ 2 + -(t + s) * p.2 ^ 2) := by ring
    rw [this, Real.exp_add, Real.exp_add]
  rw [heq, Measure.volume_eq_prod, integral_const_mul,
    integral_prod_mul (f := fun x : ℝ => Real.exp (-(t + s) * (x - s / (t + s)) ^ 2))
      (g := fun y : ℝ => Real.exp (-(t + s) * y ^ 2)),
    integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(t + s) * x ^ 2)) (s / (t + s)),
    integral_gaussian (t + s), Real.mul_self_sqrt (div_nonneg Real.pi_pos.le hts.le), mul_comm]

private lemma gaussian_2d_lintegral {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    (∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal (Real.exp (-(t * (p.1 ^ 2 + p.2 ^ 2) + s * ((1 - p.1) ^ 2 + p.2 ^ 2))))) =
      ENNReal.ofReal ((Real.pi / (t + s)) * Real.exp (-(t * s / (t + s)))) := by
  rw [← gaussian_2d_real ht hs]
  exact (ofReal_integral_eq_lintegral_ofReal (gaussian_2d_integrable ht hs)
    (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm

private lemma image_div_one_sub_Ioo :
    (fun x : ℝ => x / (1 - x)) '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
  ext v
  simp only [mem_image, mem_Ioo, mem_Ioi]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    exact div_pos hx0 (sub_pos.mpr hx1)
  · intro hv
    refine ⟨v / (1 + v), ⟨div_pos hv (by linarith), ?_⟩, ?_⟩
    · rw [div_lt_one (by linarith)]
      linarith
    · have h1v : 1 + v ≠ 0 := by linarith
      field_simp [h1v]
      ring

private lemma injOn_div_one_sub_Ioo :
    InjOn (fun x : ℝ => x / (1 - x)) (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hy1 : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
  rw [div_eq_div_iff hx1 hy1] at hxy
  linarith

private lemma hasDerivWithinAt_div_one_sub {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun t : ℝ => t / (1 - t)) (((1 - x) ^ 2)⁻¹) (Ioo (0 : ℝ) 1) x := by
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
  exact ((h1.div h2 hx1).congr_deriv (by rw [inv_eq_one_div]; ring)).hasDerivWithinAt

private lemma beta_Ioi_eq (α β : ℂ) :
    (∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (α - 1) * ((1 + v : ℝ) : ℂ) ^ (-(α + β))) =
      Complex.betaIntegral α β := by
  rw [← image_div_one_sub_Ioo]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x hx => hasDerivWithinAt_div_one_sub hx) injOn_div_one_sub_Ioo]
  unfold Complex.betaIntegral
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
  have hx0 : 0 < x := hx.1
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have h1xC : ((1 - x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1x.ne'
  have h1plus : (1 : ℝ) + x / (1 - x) = (1 - x)⁻¹ := by
    field_simp [h1x.ne']
    ring
  rw [abs_of_pos (inv_pos.mpr (sq_pos_of_pos h1x)), Complex.real_smul, h1plus,
    ofReal_cpow_div_of_pos hx0 h1x, ofReal_cpow_inv_of_pos h1x, neg_neg]
  have hinv2 : ((((1 - x) ^ 2)⁻¹ : ℝ) : ℂ) = ((1 - x : ℝ) : ℂ) ^ (-2 : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_pow, ← Complex.cpow_natCast, ← Complex.cpow_neg]
    norm_cast
  rw [hinv2]
  have hcomb :
      ((1 - x : ℝ) : ℂ) ^ (-2 : ℂ) * ((x : ℂ) ^ (α - 1) * ((1 - x : ℝ) : ℂ) ^ (-(α - 1)) *
        ((1 - x : ℝ) : ℂ) ^ (α + β)) =
      (x : ℂ) ^ (α - 1) *
        (((1 - x : ℝ) : ℂ) ^ (-2 : ℂ) * ((1 - x : ℝ) : ℂ) ^ (-(α - 1)) *
          ((1 - x : ℝ) : ℂ) ^ (α + β)) := by ring
  rw [hcomb, ← Complex.cpow_add _ _ h1xC, ← Complex.cpow_add _ _ h1xC]
  have hexp : (-2 : ℂ) + -(α - 1) + (α + β) = β - 1 := by ring
  rw [hexp]
  push_cast
  rfl

private lemma beta_Ioi_lintegral_lt_top {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) :
    (∫⁻ v in Ioi (0 : ℝ),
        ENNReal.ofReal (v ^ (α.re - 1) * (1 + v) ^ (-(α.re + β.re)))) < ⊤ := by
  rw [← image_div_one_sub_Ioo]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun x hx => hasDerivWithinAt_div_one_sub hx) injOn_div_one_sub_Ioo]
  have hconv : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (α - 1) * (1 - (x : ℂ)) ^ (β - 1))
      (Ioo (0 : ℝ) 1) volume := by
    have h := (Complex.betaIntegral_convergent hα hβ).1
    exact h.mono_set Ioo_subset_Ioc_self
  have hfin := hconv.hasFiniteIntegral
  unfold HasFiniteIntegral at hfin
  refine lt_of_le_of_lt (le_of_eq ?_) hfin
  refine setLIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
  have hx0 : 0 < x := hx.1
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have h1plus : (1 : ℝ) + x / (1 - x) = (1 - x)⁻¹ := by
    field_simp [h1x.ne']
    ring
  rw [abs_of_pos (inv_pos.mpr (sq_pos_of_pos h1x)), h1plus, ← ENNReal.ofReal_mul (by positivity)]
  rw [← ofReal_norm]
  congr 1
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have h1xsub : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
  rw [h1xsub, Complex.norm_cpow_eq_rpow_re_of_pos h1x]
  have hre1 : (α - 1).re = α.re - 1 := by simp
  have hre2 : (β - 1).re = β.re - 1 := by simp
  rw [hre1, hre2, Real.div_rpow hx0.le h1x.le, Real.inv_rpow h1x.le,
    ← Real.rpow_neg h1x.le, neg_neg]
  have hinv2 : ((1 - x) ^ 2)⁻¹ = (1 - x) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg h1x.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hinv2, div_eq_mul_inv, ← Real.rpow_neg h1x.le]
  calc
    (1 - x) ^ (-2 : ℝ) * (x ^ (α.re - 1) * (1 - x) ^ (-(α.re - 1)) * (1 - x) ^ (α.re + β.re))
      = x ^ (α.re - 1) * ((1 - x) ^ (-2 : ℝ) * (1 - x) ^ (-(α.re - 1)) * (1 - x) ^ (α.re + β.re)) := by ring
    _ = x ^ (α.re - 1) * (1 - x) ^ ((-2 : ℝ) + -(α.re - 1) + (α.re + β.re)) := by
        rw [← Real.rpow_add h1x, ← Real.rpow_add h1x]
    _ = x ^ (α.re - 1) * (1 - x) ^ (β.re - 1) := by
        congr 2
        ring

private lemma measurable_H (α β : ℂ) :
    Measurable (fun p : ℝ × ℝ =>
      (p.1 : ℂ) ^ (-(α + β)) * (p.2 : ℂ) ^ (-β) * ((1 + p.2 : ℝ) : ℂ) ^ (-1 : ℂ) *
        (Real.exp (-(p.1 * (p.2 / (1 + p.2)))) : ℂ)) := by
  have h1 : Measurable (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (-(α + β))) :=
    (Complex.continuous_ofReal.measurable.comp measurable_fst).pow_const _
  have h2 : Measurable (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (-β)) :=
    (Complex.continuous_ofReal.measurable.comp measurable_snd).pow_const _
  have h3 : Measurable (fun p : ℝ × ℝ => ((1 + p.2 : ℝ) : ℂ) ^ (-1 : ℂ)) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_const.add measurable_snd)).pow_const _
  have h4 : Measurable (fun p : ℝ × ℝ => (Real.exp (-(p.1 * (p.2 / (1 + p.2)))) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        (measurable_fst.mul (measurable_snd.div (measurable_const.add measurable_snd))).neg)
  exact ((h1.mul h2).mul h3).mul h4

private lemma H_lintegral_lt_top {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    (hαβ : (α + β).re < 1) :
    (∫⁻ p : ℝ × ℝ,
        ‖(p.1 : ℂ) ^ (-(α + β)) * (p.2 : ℂ) ^ (-β) * ((1 + p.2 : ℝ) : ℂ) ^ (-1 : ℂ) *
          (Real.exp (-(p.1 * (p.2 / (1 + p.2)))) : ℂ)‖ₑ
      ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))) < ⊤ := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  have hm := (measurable_H α β).enorm
  rw [lintegral_prod_symm _ hm.aemeasurable]
  have hinner : ∀ v ∈ Ioi (0 : ℝ),
      (∫⁻ t : ℝ,
          ‖(t : ℂ) ^ (-(α + β)) * (v : ℂ) ^ (-β) * ((1 + v : ℝ) : ℂ) ^ (-1 : ℂ) *
            (Real.exp (-(t * (v / (1 + v)))) : ℂ)‖ₑ ∂μ) =
        ENNReal.ofReal (Real.Gamma (1 - (α + β).re)) *
          ENNReal.ofReal (v ^ (α.re - 1) * (1 + v) ^ (-(α.re + β.re))) := by
    intro v hv
    simp only [mem_Ioi] at hv
    have h1v : 0 < 1 + v := by linarith
    have hv1 : 0 < v / (1 + v) := div_pos hv h1v
    have heq :
        (∫⁻ t in Ioi (0 : ℝ),
            ‖(t : ℂ) ^ (-(α + β)) * (v : ℂ) ^ (-β) * ((1 + v : ℝ) : ℂ) ^ (-1 : ℂ) *
              (Real.exp (-(t * (v / (1 + v)))) : ℂ)‖ₑ) =
          (∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (-(α + β).re) * Real.exp (-(t * (v / (1 + v))))) *
              ENNReal.ofReal (v ^ (-β.re) * (1 + v) ^ (-1 : ℝ))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      simp only [mem_Ioi] at ht
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [norm_mul, norm_mul, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht,
        Complex.norm_cpow_eq_rpow_re_of_pos hv,
        Complex.norm_cpow_eq_rpow_re_of_pos h1v,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      simp only [Complex.neg_re, Complex.one_re]
      ring
    rw [heq]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_schwinger_1d hv1 hαβ]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.div_rpow hv.le h1v.le, div_eq_mul_inv, ← Real.rpow_neg h1v.le]
    have hab : (α + β).re = α.re + β.re := Complex.add_re α β
    rw [hab]
    calc
      v ^ (α.re + β.re - 1) * (1 + v) ^ (-(α.re + β.re - 1)) * Real.Gamma (1 - (α.re + β.re)) *
          (v ^ (-β.re) * (1 + v) ^ (-1 : ℝ))
        = Real.Gamma (1 - (α.re + β.re)) *
            ((v ^ (α.re + β.re - 1) * v ^ (-β.re)) *
              ((1 + v) ^ (-(α.re + β.re - 1)) * (1 + v) ^ (-1 : ℝ))) := by ring
      _ = Real.Gamma (1 - (α.re + β.re)) *
            (v ^ ((α.re + β.re - 1) + (-β.re)) *
              (1 + v) ^ ((-(α.re + β.re - 1)) + (-1 : ℝ))) := by
          rw [← Real.rpow_add hv, ← Real.rpow_add h1v]
      _ = Real.Gamma (1 - (α.re + β.re)) * (v ^ (α.re - 1) * (1 + v) ^ (-(α.re + β.re))) := by
          congr 2 <;> congr 1 <;> ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (beta_Ioi_lintegral_lt_top hα hβ)

private lemma H_integral_eq {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    (hαβ : (α + β).re < 1) :
    (∫ t in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
        (t : ℂ) ^ (-(α + β)) * (v : ℂ) ^ (-β) * ((1 + v : ℝ) : ℂ) ^ (-1 : ℂ) *
          (Real.exp (-(t * (v / (1 + v)))) : ℂ)) =
      Complex.Gamma (1 - (α + β)) * Complex.betaIntegral α β := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  have hint : Integrable (fun p : ℝ × ℝ =>
      (p.1 : ℂ) ^ (-(α + β)) * (p.2 : ℂ) ^ (-β) * ((1 + p.2 : ℝ) : ℂ) ^ (-1 : ℂ) *
        (Real.exp (-(p.1 * (p.2 / (1 + p.2)))) : ℂ)) (μ.prod μ) :=
    ⟨(measurable_H α β).aestronglyMeasurable, H_lintegral_lt_top hα hβ hαβ⟩
  rw [integral_integral_swap hint]
  have hinner : ∀ v ∈ Ioi (0 : ℝ),
      (∫ t in Ioi (0 : ℝ),
          (t : ℂ) ^ (-(α + β)) * (v : ℂ) ^ (-β) * ((1 + v : ℝ) : ℂ) ^ (-1 : ℂ) *
            (Real.exp (-(t * (v / (1 + v)))) : ℂ)) =
        Complex.Gamma (1 - (α + β)) *
          ((v : ℂ) ^ (α - 1) * ((1 + v : ℝ) : ℂ) ^ (-(α + β))) := by
    intro v hv
    simp only [mem_Ioi] at hv
    have h1v : 0 < 1 + v := by linarith
    have hv1 : 0 < v / (1 + v) := div_pos hv h1v
    have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    have h1vC : ((1 + v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1v.ne'
    have hpull :
        (∫ t in Ioi (0 : ℝ),
            (t : ℂ) ^ (-(α + β)) * (v : ℂ) ^ (-β) * ((1 + v : ℝ) : ℂ) ^ (-1 : ℂ) *
              (Real.exp (-(t * (v / (1 + v)))) : ℂ)) =
          ((v : ℂ) ^ (-β) * ((1 + v : ℝ) : ℂ) ^ (-1 : ℂ)) *
            (∫ t in Ioi (0 : ℝ),
              (t : ℂ) ^ (-(α + β)) * (Real.exp (-(t * (v / (1 + v)))) : ℂ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => by ring)
    rw [hpull, schwinger_1d hv1 hαβ, ofReal_cpow_div_of_pos hv h1v]
    calc
      (v : ℂ) ^ (-β) * ((1 + v : ℝ) : ℂ) ^ (-1 : ℂ) *
          ((v : ℂ) ^ (α + β - 1) * ((1 + v : ℝ) : ℂ) ^ (-(α + β - 1)) *
            Complex.Gamma (1 - (α + β)))
        = Complex.Gamma (1 - (α + β)) *
            (((v : ℂ) ^ (-β) * (v : ℂ) ^ (α + β - 1)) *
              (((1 + v : ℝ) : ℂ) ^ (-1 : ℂ) * ((1 + v : ℝ) : ℂ) ^ (-(α + β - 1)))) := by ring
      _ = Complex.Gamma (1 - (α + β)) *
            ((v : ℂ) ^ (-β + (α + β - 1)) *
              ((1 + v : ℝ) : ℂ) ^ ((-1 : ℂ) + -(α + β - 1))) := by
          rw [← Complex.cpow_add _ _ hvC, ← Complex.cpow_add _ _ h1vC]
      _ = Complex.Gamma (1 - (α + β)) *
            ((v : ℂ) ^ (α - 1) * ((1 + v : ℝ) : ℂ) ^ (-(α + β))) := by
          congr 2 <;> congr 1 <;> ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul, beta_Ioi_eq]

private lemma measurable_F (α β : ℂ) :
    Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      (q.1.1 : ℂ) ^ (-α) * (q.1.2 : ℂ) ^ (-β) *
        (Real.exp (-(q.1.1 * (q.2.1 ^ 2 + q.2.2 ^ 2) +
          q.1.2 * ((1 - q.2.1) ^ 2 + q.2.2 ^ 2))) : ℂ)) := by
  have ht : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1) := measurable_fst.comp measurable_fst
  have hs : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.2) := measurable_snd.comp measurable_fst
  have hx : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.1) := measurable_fst.comp measurable_snd
  have hy : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.2) := measurable_snd.comp measurable_snd
  have h1 : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => (q.1.1 : ℂ) ^ (-α)) :=
    (Complex.continuous_ofReal.measurable.comp ht).pow_const _
  have h2 : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => (q.1.2 : ℂ) ^ (-β)) :=
    (Complex.continuous_ofReal.measurable.comp hs).pow_const _
  have h3 : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      (Real.exp (-(q.1.1 * (q.2.1 ^ 2 + q.2.2 ^ 2) +
        q.1.2 * ((1 - q.2.1) ^ 2 + q.2.2 ^ 2))) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        ((ht.mul ((hx.pow_const 2).add (hy.pow_const 2))).add
          (hs.mul (((measurable_const.sub hx).pow_const 2).add (hy.pow_const 2)))).neg)
  exact (h1.mul h2).mul h3

private lemma F_integrable {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    (hαβ : (α + β).re < 1) :
    Integrable
      (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        (q.1.1 : ℂ) ^ (-α) * (q.1.2 : ℂ) ^ (-β) *
          (Real.exp (-(q.1.1 * (q.2.1 ^ 2 + q.2.2 ^ 2) +
            q.1.2 * ((1 - q.2.1) ^ 2 + q.2.2 ^ 2))) : ℂ))
      (((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))).prod volume) := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  refine ⟨(measurable_F α β).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [lintegral_prod _ (measurable_F α β).enorm.aemeasurable]
  have hts_inner : ∀ ts : ℝ × ℝ, 0 < ts.1 → 0 < ts.2 →
      (∫⁻ xy : ℝ × ℝ,
          ‖(ts.1 : ℂ) ^ (-α) * (ts.2 : ℂ) ^ (-β) *
            (Real.exp (-(ts.1 * (xy.1 ^ 2 + xy.2 ^ 2) +
              ts.2 * ((1 - xy.1) ^ 2 + xy.2 ^ 2))) : ℂ)‖ₑ) =
        ENNReal.ofReal Real.pi *
          ENNReal.ofReal (ts.1 ^ (-α.re) * ts.2 ^ (-β.re) * (ts.1 + ts.2)⁻¹ *
            Real.exp (-(ts.1 * ts.2 / (ts.1 + ts.2)))) := by
    intro ⟨t, s⟩ ht hs
    have hpull :
        (∫⁻ xy : ℝ × ℝ,
            ‖(t : ℂ) ^ (-α) * (s : ℂ) ^ (-β) *
              (Real.exp (-(t * (xy.1 ^ 2 + xy.2 ^ 2) +
                s * ((1 - xy.1) ^ 2 + xy.2 ^ 2))) : ℂ)‖ₑ) =
          ENNReal.ofReal (t ^ (-α.re) * s ^ (-β.re)) *
            ∫⁻ xy : ℝ × ℝ,
              ENNReal.ofReal (Real.exp (-(t * (xy.1 ^ 2 + xy.2 ^ 2) +
                s * ((1 - xy.1) ^ 2 + xy.2 ^ 2)))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr (fun xy => ?_)
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [norm_mul, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht,
        Complex.norm_cpow_eq_rpow_re_of_pos hs,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      simp only [Complex.neg_re]
    rw [hpull, gaussian_2d_lintegral ht hs, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul Real.pi_pos.le]
    congr 1
    ring
  have hstep1 :
      (∫⁻ ts : ℝ × ℝ,
          ∫⁻ xy : ℝ × ℝ,
            ‖(ts.1 : ℂ) ^ (-α) * (ts.2 : ℂ) ^ (-β) *
              (Real.exp (-(ts.1 * (xy.1 ^ 2 + xy.2 ^ 2) +
                ts.2 * ((1 - xy.1) ^ 2 + xy.2 ^ 2))) : ℂ)‖ₑ ∂volume ∂(μ.prod μ)) =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal Real.pi *
            ENNReal.ofReal (t ^ (-α.re) * s ^ (-β.re) * (t + s)⁻¹ *
              Real.exp (-(t * s / (t + s)))) := by
    rw [lintegral_prod _ ((measurable_F α β).enorm.lintegral_prod_right').aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    refine setLIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    exact hts_inner (t, s) ht hs
  rw [hstep1]
  have hstep2 : ∀ t ∈ Ioi (0 : ℝ),
      (∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal Real.pi *
            ENNReal.ofReal (t ^ (-α.re) * s ^ (-β.re) * (t + s)⁻¹ *
              Real.exp (-(t * s / (t + s))))) =
        ENNReal.ofReal Real.pi *
          ∫⁻ v in Ioi (0 : ℝ),
            ‖(t : ℂ) ^ (-(α + β)) * (v : ℂ) ^ (-β) * ((1 + v : ℝ) : ℂ) ^ (-1 : ℂ) *
              (Real.exp (-(t * (v / (1 + v)))) : ℂ)‖ₑ := by
    intro t ht
    simp only [mem_Ioi] at ht
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have himg : (fun v : ℝ => t * v) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext s
      simp only [mem_image, mem_Ioi]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact mul_pos ht hv
      · intro hs; exact ⟨s / t, div_pos hs ht, mul_div_cancel₀ s ht.ne'⟩
    have hinj : InjOn (fun v : ℝ => t * v) (Ioi (0 : ℝ)) :=
      fun x _ y _ h => mul_left_cancel₀ ht.ne' h
    have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => t * u) t (Ioi (0 : ℝ)) v :=
      fun v _ => by simpa [mul_one] using (hasDerivAt_id v |>.const_mul t).hasDerivWithinAt
    conv_lhs => rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
    simp only [mem_Ioi] at hv
    have h1v : 0 < 1 + v := by linarith
    rw [abs_of_pos ht, ← ENNReal.ofReal_mul ht.le, ← ofReal_norm]
    congr 1
    rw [norm_mul, norm_mul, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos ht,
      Complex.norm_cpow_eq_rpow_re_of_pos hv,
      Complex.norm_cpow_eq_rpow_re_of_pos h1v,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
    rw [Real.mul_rpow ht.le hv.le]
    have hts_eq : t + t * v = t * (1 + v) := by ring
    have hfrac : t * (t * v) / (t + t * v) = t * (v / (1 + v)) := by
      rw [hts_eq]
      field_simp [ht.ne', h1v.ne']
    rw [hfrac, hts_eq, mul_inv, Real.rpow_neg_one]
    have htp : t * (t ^ (-α.re) * t ^ (-β.re) * t⁻¹) = t ^ (-(α.re + β.re)) := by
      have h1 : t * (t ^ (-α.re) * t ^ (-β.re) * t⁻¹) = (t ^ (-α.re) * t ^ (-β.re)) * (t⁻¹ * t) := by ring
      rw [h1, inv_mul_cancel₀ ht.ne', mul_one, ← Real.rpow_add ht]
      congr 1
      ring
    calc
      t * (t ^ (-α.re) * (t ^ (-β.re) * v ^ (-β.re)) * (t⁻¹ * (1 + v)⁻¹) *
          Real.exp (-(t * (v / (1 + v)))))
        = (t * (t ^ (-α.re) * t ^ (-β.re) * t⁻¹)) * v ^ (-β.re) * (1 + v)⁻¹ *
            Real.exp (-(t * (v / (1 + v)))) := by ring
      _ = t ^ (-(α.re + β.re)) * v ^ (-β.re) * (1 + v)⁻¹ *
            Real.exp (-(t * (v / (1 + v)))) := by rw [htp]
  rw [setLIntegral_congr_fun measurableSet_Ioi hstep2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← lintegral_prod _ (measurable_H α β).enorm.aemeasurable]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (H_lintegral_lt_top hα hβ hαβ)

private lemma ae_pos_sq_sum :
    ∀ᵐ p : ℝ × ℝ, 0 < p.1 ^ 2 + p.2 ^ 2 ∧ 0 < (1 - p.1) ^ 2 + p.2 ^ 2 := by
  have hfin : ({((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)).Finite :=
    Set.toFinite _
  have hzero : volume ({((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) = 0 :=
    hfin.measure_zero volume
  have hae : ∀ᵐ p : ℝ × ℝ, p ∉ ({((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) := by
    rw [ae_iff]
    convert hzero using 2
    ext p
    simp [or_iff_not_imp_left]
  filter_upwards [hae] with ⟨x, y⟩ hp
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or] at hp
  constructor
  · have hnn : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    refine lt_of_le_of_ne hnn (fun h => hp.1 ?_)
    have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact ⟨sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp hy⟩
  · have hnn : 0 ≤ (1 - x) ^ 2 + y ^ 2 := by positivity
    refine lt_of_le_of_ne hnn (fun h => hp.2 ?_)
    have hx : (1 - x) ^ 2 = 0 := by nlinarith [sq_nonneg (1 - x), sq_nonneg y]
    have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg (1 - x), sq_nonneg y]
    exact ⟨by linarith [sq_eq_zero_iff.mp hx], sq_eq_zero_iff.mp hy⟩

private lemma main_identity {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    (hαβ : (α + β).re < 1) :
    (∫ p : ℝ × ℝ,
        ((p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) ^ (α - 1) *
          (((1 - p.1) ^ 2 + p.2 ^ 2 : ℝ) : ℂ) ^ (β - 1)) =
      (Complex.sin ((Real.pi : ℂ) * α) * Complex.sin ((Real.pi : ℂ) * β) /
          Complex.sin ((Real.pi : ℂ) * (α + β))) *
        (Complex.betaIntegral α β) ^ 2 := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun q =>
    (q.1.1 : ℂ) ^ (-α) * (q.1.2 : ℂ) ^ (-β) *
      (Real.exp (-(q.1.1 * (q.2.1 ^ 2 + q.2.2 ^ 2) +
        q.1.2 * ((1 - q.2.1) ^ 2 + q.2.2 ^ 2))) : ℂ)
  have hF : Integrable F ((μ.prod μ).prod volume) := F_integrable hα hβ hαβ
  have hα1 : α.re < 1 := by
    have : α.re + β.re < 1 := by simpa [Complex.add_re] using hαβ
    linarith
  have hβ1 : β.re < 1 := by
    have : α.re + β.re < 1 := by simpa [Complex.add_re] using hαβ
    linarith
  -- Order 1: integrate (x, y) first, then (t, s)
  have horder1 : (∫ q, F q ∂((μ.prod μ).prod volume)) =
      (Real.pi : ℂ) * Complex.Gamma (1 - (α + β)) * Complex.betaIntegral α β := by
    rw [integral_prod F hF]
    have hinner_xy : ∀ ts : ℝ × ℝ, 0 < ts.1 → 0 < ts.2 →
        (∫ xy : ℝ × ℝ, F (ts, xy)) =
          (Real.pi : ℂ) *
            ((ts.1 : ℂ) ^ (-α) * (ts.2 : ℂ) ^ (-β) * ((ts.1 + ts.2 : ℝ) : ℂ) ^ (-1 : ℂ) *
              (Real.exp (-(ts.1 * ts.2 / (ts.1 + ts.2))) : ℂ)) := by
      intro ⟨t, s⟩ ht hs
      dsimp only [F]
      rw [integral_const_mul, integral_ofReal_complex, gaussian_2d_real ht hs,
        ofReal_cpow_neg_one]
      push_cast
      ring
    have hG_int : Integrable (fun ts : ℝ × ℝ => ∫ xy : ℝ × ℝ, F (ts, xy)) (μ.prod μ) :=
      hF.integral_prod_left
    rw [integral_prod _ hG_int]
    have houter :
        (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), ∫ xy : ℝ × ℝ, F ((t, s), xy)) =
          (Real.pi : ℂ) *
            ∫ t in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
              (t : ℂ) ^ (-(α + β)) * (v : ℂ) ^ (-β) * ((1 + v : ℝ) : ℂ) ^ (-1 : ℂ) *
                (Real.exp (-(t * (v / (1 + v)))) : ℂ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      simp only [mem_Ioi] at ht
      have hcongr :
          (∫ s in Ioi (0 : ℝ), ∫ xy : ℝ × ℝ, F ((t, s), xy)) =
            (Real.pi : ℂ) *
              ∫ s in Ioi (0 : ℝ),
                (t : ℂ) ^ (-α) * (s : ℂ) ^ (-β) * ((t + s : ℝ) : ℂ) ^ (-1 : ℂ) *
                  (Real.exp (-(t * s / (t + s))) : ℂ) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi (fun s hs => hinner_xy (t, s) ht hs)
      rw [hcongr]
      congr 1
      have hscale := integral_comp_mul_left_Ioi
        (fun s : ℝ => (t : ℂ) ^ (-α) * (s : ℂ) ^ (-β) * ((t + s : ℝ) : ℂ) ^ (-1 : ℂ) *
          (Real.exp (-(t * s / (t + s))) : ℂ)) (0 : ℝ) ht
      rw [mul_zero] at hscale
      have hscale' :
          (∫ s in Ioi (0 : ℝ),
              (t : ℂ) ^ (-α) * (s : ℂ) ^ (-β) * ((t + s : ℝ) : ℂ) ^ (-1 : ℂ) *
                (Real.exp (-(t * s / (t + s))) : ℂ)) =
            (t : ℂ) *
              ∫ v in Ioi (0 : ℝ),
                (t : ℂ) ^ (-α) * ((t * v : ℝ) : ℂ) ^ (-β) * ((t + t * v : ℝ) : ℂ) ^ (-1 : ℂ) *
                  (Real.exp (-(t * (t * v) / (t + t * v))) : ℂ) := by
        have hmul := congrArg (fun z : ℂ => (t : ℂ) * z) hscale
        rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne',
          Complex.ofReal_one, one_mul] at hmul
        exact hmul.symm
      rw [hscale', ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
      simp only [mem_Ioi] at hv
      have h1v : 0 < 1 + v := by linarith
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hts_eq : t + t * v = t * (1 + v) := by ring
      have hfrac : t * (t * v) / (t + t * v) = t * (v / (1 + v)) := by
        rw [hts_eq]
        field_simp [ht.ne', h1v.ne']
      rw [hfrac, hts_eq, ofReal_cpow_mul_ofReal_pos ht hv, ofReal_cpow_mul_ofReal_pos ht h1v,
        ofReal_cpow_neg_one]
      have htp : (t : ℂ) * ((t : ℂ) ^ (-α) * (t : ℂ) ^ (-β) * ((t⁻¹ : ℝ) : ℂ)) =
          (t : ℂ) ^ (-(α + β)) := by
        rw [Complex.ofReal_inv]
        have h1 : (t : ℂ) * ((t : ℂ) ^ (-α) * (t : ℂ) ^ (-β) * (t : ℂ)⁻¹) =
            ((t : ℂ) * (t : ℂ)⁻¹) * ((t : ℂ) ^ (-α) * (t : ℂ) ^ (-β)) := by ring
        rw [h1, mul_inv_cancel₀ htC, one_mul, ← Complex.cpow_add _ _ htC]
        congr 1
        ring
      calc
        (t : ℂ) * ((t : ℂ) ^ (-α) * ((t : ℂ) ^ (-β) * (v : ℂ) ^ (-β)) *
            (((t⁻¹ : ℝ) : ℂ) * ((1 + v : ℝ) : ℂ) ^ (-1 : ℂ)) *
            (Real.exp (-(t * (v / (1 + v)))) : ℂ))
          = ((t : ℂ) * ((t : ℂ) ^ (-α) * (t : ℂ) ^ (-β) * ((t⁻¹ : ℝ) : ℂ))) *
              (v : ℂ) ^ (-β) * ((1 + v : ℝ) : ℂ) ^ (-1 : ℂ) *
              (Real.exp (-(t * (v / (1 + v)))) : ℂ) := by ring
        _ = (t : ℂ) ^ (-(α + β)) * (v : ℂ) ^ (-β) * ((1 + v : ℝ) : ℂ) ^ (-1 : ℂ) *
              (Real.exp (-(t * (v / (1 + v)))) : ℂ) := by rw [htp]
    rw [houter, H_integral_eq hα hβ hαβ, mul_assoc]
  -- Order 2: integrate (t, s) first, then (x, y)
  have horder2 : (∫ q, F q ∂((μ.prod μ).prod volume)) =
      Complex.Gamma (1 - α) * Complex.Gamma (1 - β) *
        ∫ p : ℝ × ℝ,
          ((p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) ^ (α - 1) *
            (((1 - p.1) ^ 2 + p.2 ^ 2 : ℝ) : ℂ) ^ (β - 1) := by
    rw [integral_prod_symm F hF, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_pos_sq_sum] with p ⟨hp1, hp2⟩
    have hsplit : (fun ts : ℝ × ℝ => F (ts, p)) =
        fun ts : ℝ × ℝ =>
          ((ts.1 : ℂ) ^ (-α) * (Real.exp (-(ts.1 * (p.1 ^ 2 + p.2 ^ 2))) : ℂ)) *
            ((ts.2 : ℂ) ^ (-β) * (Real.exp (-(ts.2 * ((1 - p.1) ^ 2 + p.2 ^ 2))) : ℂ)) := by
      ext ⟨t, s⟩
      dsimp only [F]
      rw [neg_add, Real.exp_add, Complex.ofReal_mul]
      ring
    rw [hsplit,
      integral_prod_mul (f := fun t : ℝ => (t : ℂ) ^ (-α) * (Real.exp (-(t * (p.1 ^ 2 + p.2 ^ 2))) : ℂ))
        (g := fun s : ℝ => (s : ℂ) ^ (-β) * (Real.exp (-(s * ((1 - p.1) ^ 2 + p.2 ^ 2))) : ℂ)),
      schwinger_1d hp1 hα1, schwinger_1d hp2 hβ1]
    ring
  -- Combine Order 1 = Order 2 and apply Euler reflection + Beta-Gamma identity
  have heq :
      Complex.Gamma (1 - α) * Complex.Gamma (1 - β) *
          ∫ p : ℝ × ℝ,
            ((p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) ^ (α - 1) *
              (((1 - p.1) ^ 2 + p.2 ^ 2 : ℝ) : ℂ) ^ (β - 1) =
        (Real.pi : ℂ) * Complex.Gamma (1 - (α + β)) * Complex.betaIntegral α β :=
    horder2.symm.trans horder1
  have hαβ_pos : 0 < (α + β).re := by
    rw [Complex.add_re]
    linarith
  have hsin_α : Complex.sin ((Real.pi : ℂ) * α) ≠ 0 := sin_pi_mul_ne_zero hα hα1
  have hsin_β : Complex.sin ((Real.pi : ℂ) * β) ≠ 0 := sin_pi_mul_ne_zero hβ hβ1
  have hsin_αβ : Complex.sin ((Real.pi : ℂ) * (α + β)) ≠ 0 := sin_pi_mul_ne_zero hαβ_pos hαβ
  have hGα : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hα
  have hGβ : Complex.Gamma β ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hβ
  have hGαβ : Complex.Gamma (α + β) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hαβ_pos
  have hG1α : Complex.Gamma (1 - α) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [hα1])
  have hG1β : Complex.Gamma (1 - β) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [hβ1])
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have href_α := Complex.Gamma_mul_Gamma_one_sub α
  have href_β := Complex.Gamma_mul_Gamma_one_sub β
  have href_αβ := Complex.Gamma_mul_Gamma_one_sub (α + β)
  have hbeta := Complex.Gamma_mul_Gamma_eq_betaIntegral hα hβ
  have h1α : Complex.Gamma (1 - α) =
      (Real.pi : ℂ) / (Complex.sin ((Real.pi : ℂ) * α) * Complex.Gamma α) := by
    have hmul : Complex.Gamma α * Complex.Gamma (1 - α) =
        (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * α) := href_α
    rw [eq_div_iff (mul_ne_zero hsin_α hGα)]
    have h2 := congrArg (fun z : ℂ => z * Complex.sin ((Real.pi : ℂ) * α)) hmul
    rw [div_mul_cancel₀ _ hsin_α] at h2
    linear_combination h2
  have h1β : Complex.Gamma (1 - β) =
      (Real.pi : ℂ) / (Complex.sin ((Real.pi : ℂ) * β) * Complex.Gamma β) := by
    have hmul : Complex.Gamma β * Complex.Gamma (1 - β) =
        (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * β) := href_β
    rw [eq_div_iff (mul_ne_zero hsin_β hGβ)]
    have h2 := congrArg (fun z : ℂ => z * Complex.sin ((Real.pi : ℂ) * β)) hmul
    rw [div_mul_cancel₀ _ hsin_β] at h2
    linear_combination h2
  have h1αβ : Complex.Gamma (1 - (α + β)) =
      (Real.pi : ℂ) / (Complex.sin ((Real.pi : ℂ) * (α + β)) * Complex.Gamma (α + β)) := by
    have hmul : Complex.Gamma (α + β) * Complex.Gamma (1 - (α + β)) =
        (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (α + β)) := href_αβ
    rw [eq_div_iff (mul_ne_zero hsin_αβ hGαβ)]
    have h2 := congrArg (fun z : ℂ => z * Complex.sin ((Real.pi : ℂ) * (α + β))) hmul
    rw [div_mul_cancel₀ _ hsin_αβ] at h2
    linear_combination h2
  have hI :
      (∫ p : ℝ × ℝ,
          ((p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) ^ (α - 1) *
            (((1 - p.1) ^ 2 + p.2 ^ 2 : ℝ) : ℂ) ^ (β - 1)) =
        (Real.pi : ℂ) * Complex.Gamma (1 - (α + β)) * Complex.betaIntegral α β /
          (Complex.Gamma (1 - α) * Complex.Gamma (1 - β)) :=
    eq_div_of_mul_eq (mul_ne_zero hG1α hG1β) (by rw [mul_comm]; exact heq)
  rw [hI, h1α, h1β, h1αβ]
  have hB : Complex.betaIntegral α β = Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β) :=
    eq_div_of_mul_eq hGαβ (by rw [mul_comm]; exact hbeta.symm)
  rw [hB]
  field_simp [hpi, hsin_α, hsin_β, hsin_αβ, hGα, hGβ, hGαβ]

end MO452277Proof

theorem OMA.solution : type_of% @OMA.S_mo_452277.main := by
  intro α β hα hβ hαβ
  exact MO452277Proof.main_identity hα hβ hαβ
