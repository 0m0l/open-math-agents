import OMAStatements.S_mo_422484
import Mathlib

open MeasureTheory ProbabilityTheory Real NNReal

namespace OMA.P422484

/-- Unnormalized three-component Gaussian mixture with centers -1, 0, 1. -/
noncomputable def hh (a k x : ℝ) : ℝ :=
  k * rexp (-a * (x - -1) ^ 2) + rexp (-a * (x - 0) ^ 2) + k * rexp (-a * (x - 1) ^ 2)

noncomputable def h1 (a k x : ℝ) : ℝ :=
  k * (-2 * a * (x - -1) * rexp (-a * (x - -1) ^ 2)) + -2 * a * (x - 0) * rexp (-a * (x - 0) ^ 2)
    + k * (-2 * a * (x - 1) * rexp (-a * (x - 1) ^ 2))

noncomputable def h2 (a k x : ℝ) : ℝ :=
  k * ((4 * a ^ 2 * (x - -1) ^ 2 - 2 * a) * rexp (-a * (x - -1) ^ 2))
    + (4 * a ^ 2 * (x - 0) ^ 2 - 2 * a) * rexp (-a * (x - 0) ^ 2)
    + k * ((4 * a ^ 2 * (x - 1) ^ 2 - 2 * a) * rexp (-a * (x - 1) ^ 2))

theorem hexp (a μ x : ℝ) :
    HasDerivAt (fun y => rexp (-a * (y - μ) ^ 2)) (-2 * a * (x - μ) * rexp (-a * (x - μ) ^ 2)) x := by
  have := ((((hasDerivAt_id x).sub_const μ).pow 2).const_mul (-a)).exp
  exact this.congr_deriv (by simp; ring)

theorem hexp2 (a μ x : ℝ) :
    HasDerivAt (fun y => -2 * a * (y - μ) * rexp (-a * (y - μ) ^ 2))
      ((4 * a ^ 2 * (x - μ) ^ 2 - 2 * a) * rexp (-a * (x - μ) ^ 2)) x := by
  have := (((hasDerivAt_id x).sub_const μ).const_mul (-2 * a)).mul (hexp a μ x)
  exact this.congr_deriv (by simp; ring)

theorem hh_deriv (a k x : ℝ) : HasDerivAt (hh a k) (h1 a k x) x :=
  (((hexp a (-1) x).const_mul k).add (hexp a 0 x)).add ((hexp a 1 x).const_mul k)

theorem h1_deriv (a k x : ℝ) : HasDerivAt (h1 a k) (h2 a k x) x :=
  (((hexp2 a (-1) x).const_mul k).add (hexp2 a 0 x)).add ((hexp2 a 1 x).const_mul k)

theorem hh_pos (a k x : ℝ) (hk : 0 < k) : 0 < hh a k x := by
  unfold hh; positivity

theorem dd_log (a k c : ℝ) (hk : 0 < k) (hc : 0 < c) (x : ℝ) :
    deriv (deriv (fun y => Real.log (c * hh a k y))) x
      = (h2 a k x * hh a k x - h1 a k x * h1 a k x) / hh a k x ^ 2 := by
  have d1 : ∀ y, HasDerivAt (fun y => Real.log (c * hh a k y)) (h1 a k y / hh a k y) y := by
    intro y
    have hp := hh_pos a k y hk
    have := ((hh_deriv a k y).const_mul c).log (by positivity)
    exact this.congr_deriv (by field_simp)
  have e : deriv (fun y => Real.log (c * hh a k y)) = fun y => h1 a k y / hh a k y :=
    funext fun y => (d1 y).deriv
  rw [e]
  exact ((h1_deriv a k x).div (hh_deriv a k x) (hh_pos a k x hk).ne').deriv

theorem curv_eq (f : ℝ → ℝ) (x u : ℝ) :
    OMA.S_mo_422484.curvature f x u = -(u ^ 2 * deriv (deriv (fun y => Real.log (f y))) x) := by
  unfold OMA.S_mo_422484.curvature
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  simp [Fin.prod_const, iteratedDeriv_succ, iteratedDeriv_one]

/-- The algebraic identity behind the log-Hessian. -/
theorem key_id (a k x : ℝ) :
    h2 a k x * hh a k x - h1 a k x * h1 a k x
      = -2 * a * hh a k x ^ 2 + 4 * a ^ 2 * (k * rexp (-a * (x - 0) ^ 2) *
          (rexp (-a * (x - -1) ^ 2) + rexp (-a * (x - 1) ^ 2))
          + 4 * k ^ 2 * (rexp (-a * (x - -1) ^ 2) * rexp (-a * (x - 1) ^ 2))) := by
  unfold h2 hh h1; ring

noncomputable def kk : ℝ := rexp 5 / 5

theorem kk_pos : 0 < kk := by unfold kk; positivity

noncomputable def w0 : ℝ := 1 / (1 + 2 * kk)
noncomputable def w : ℝ := kk / (1 + 2 * kk)

theorem w0_pos : 0 < w0 := by have := kk_pos; unfold w0; positivity
theorem w_pos : 0 < w := by have := kk_pos; unfold w; positivity

noncomputable def mix (v : ℝ≥0) (x : ℝ) : ℝ :=
  w * gaussianPDFReal (-1) v x + w0 * gaussianPDFReal 0 v x + w * gaussianPDFReal 1 v x

theorem mix_eq (a : ℝ) (v : ℝ≥0) (hv : (v : ℝ) = 1 / (2 * a)) (ha : 0 < a) :
    mix v = fun x => w0 * (√(2 * π * v))⁻¹ * hh a kk x := by
  funext x
  have e : ∀ μ : ℝ, -(x - μ) ^ 2 / (2 * (v : ℝ)) = -a * (x - μ) ^ 2 := by
    intro μ; rw [hv]; field_simp
  have hw : w = kk * w0 := by unfold w w0; field_simp
  simp only [mix, gaussianPDFReal, hh, e, hw]
  ring

theorem mix_pos (v : ℝ≥0) (hv : v ≠ 0) (x : ℝ) : 0 < mix v x := by
  have := gaussianPDFReal_pos (-1) v x hv
  have := gaussianPDFReal_pos 0 v x hv
  have := gaussianPDFReal_pos 1 v x hv
  have := w_pos; have := w0_pos
  unfold mix; positivity

theorem mix_smooth (v : ℝ≥0) : ContDiff ℝ 2 (mix v) := by
  unfold mix gaussianPDFReal; fun_prop

theorem mix_density (v : ℝ≥0) (hv : v ≠ 0) :
    OMA.S_mo_422484.density volume (mix v) =
      ENNReal.ofReal w • gaussianReal (-1) v + ENNReal.ofReal w0 • gaussianReal 0 v
        + ENNReal.ofReal w • gaussianReal 1 v := by
  have hf : (fun x => ENNReal.ofReal (mix v x)) =
      ENNReal.ofReal w • gaussianPDF (-1) v + ENNReal.ofReal w0 • gaussianPDF 0 v
        + ENNReal.ofReal w • gaussianPDF 1 v := by
    funext x
    have := w_pos; have := w0_pos
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gaussianPDF, mix]
    have hA : 0 ≤ w * gaussianPDFReal (-1) v x := mul_nonneg w_pos.le (gaussianPDFReal_nonneg _ _ _)
    have hB : 0 ≤ w0 * gaussianPDFReal 0 v x := mul_nonneg w0_pos.le (gaussianPDFReal_nonneg _ _ _)
    have hC : 0 ≤ w * gaussianPDFReal 1 v x := mul_nonneg w_pos.le (gaussianPDFReal_nonneg _ _ _)
    rw [ENNReal.ofReal_add (add_nonneg hA hB) hC, ENNReal.ofReal_add hA hB,
      ENNReal.ofReal_mul w_pos.le, ENNReal.ofReal_mul w0_pos.le, ENNReal.ofReal_mul w_pos.le]
  unfold OMA.S_mo_422484.density
  rw [hf, withDensity_add_left (by fun_prop), withDensity_add_left (by fun_prop),
    withDensity_smul _ (measurable_gaussianPDF _ _), withDensity_smul _ (measurable_gaussianPDF _ _),
    withDensity_smul _ (measurable_gaussianPDF _ _), ← gaussianReal_of_var_ne_zero _ hv,
    ← gaussianReal_of_var_ne_zero _ hv, ← gaussianReal_of_var_ne_zero _ hv]

theorem ww : w + w0 + w = 1 := by
  have := kk_pos
  unfold w w0; field_simp; ring

theorem mix_prob (v : ℝ≥0) (hv : v ≠ 0) :
    IsProbabilityMeasure (OMA.S_mo_422484.density volume (mix v)) := by
  rw [mix_density v hv]
  constructor
  have := w_pos; have := w0_pos
  simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add w_pos.le w0_pos.le,
    ← ENNReal.ofReal_add (add_pos w_pos w0_pos).le w_pos.le, ww, ENNReal.ofReal_one]

theorem conv_eq :
    OMA.S_mo_422484.density volume (mix (1 / 10 + 1 / 40)) =
      OMA.S_mo_422484.density volume (mix (1 / 10)) ∗ gaussianReal 0 (1 / 40) := by
  rw [mix_density _ (by norm_num), mix_density _ (by norm_num), Measure.add_conv, Measure.add_conv,
    Measure.conv_smul_left, Measure.conv_smul_left, Measure.conv_smul_left,
    gaussianReal_conv_gaussianReal, gaussianReal_conv_gaussianReal, gaussianReal_conv_gaussianReal]
  simp only [add_zero]

end OMA.P422484

open OMA.P422484 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422484.main) := by
  intro H
  have hv1 : ((1 / 10 : ℝ≥0) : ℝ) = 1 / (2 * 5) := by push_cast; norm_num
  have hv2 : ((1 / 10 + 1 / 40 : ℝ≥0) : ℝ) = 1 / (2 * 4) := by push_cast; norm_num
  have hc1 : 0 < w0 * (√(2 * π * ((1 / 10 : ℝ≥0) : ℝ)))⁻¹ := by have := w0_pos; positivity
  have hc2 : 0 < w0 * (√(2 * π * ((1 / 10 + 1 / 40 : ℝ≥0) : ℝ)))⁻¹ := by
    have := w0_pos; positivity
  have ek : kk ^ 2 * rexp (-10) = 1 / 25 := by
    unfold kk
    have : rexp 5 ^ 2 * rexp (-10) = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; norm_num
    linear_combination this / 25
  -- curvature of mix (1/10) in closed form
  have cp : ∀ x u, OMA.S_mo_422484.curvature (mix (1 / 10)) x u
      = -(u ^ 2 * ((h2 5 kk x * hh 5 kk x - h1 5 kk x * h1 5 kk x) / hh 5 kk x ^ 2)) := by
    intro x u
    rw [curv_eq, mix_eq 5 _ hv1 (by norm_num), dd_log 5 kk _ kk_pos hc1]
  have cq : ∀ x u, OMA.S_mo_422484.curvature (mix (1 / 10 + 1 / 40)) x u
      = -(u ^ 2 * ((h2 4 kk x * hh 4 kk x - h1 4 kk x * h1 4 kk x) / hh 4 kk x ^ 2)) := by
    intro x u
    rw [curv_eq, mix_eq 4 _ hv2 (by norm_num), dd_log 4 kk _ kk_pos hc2]
  -- global lower bound -20 for p
  have pbound : ∀ x, h2 5 kk x * hh 5 kk x - h1 5 kk x * h1 5 kk x ≤ 20 * hh 5 kk x ^ 2 := by
    intro x
    rw [key_id]
    have e2 : rexp (-5 * (x - -1) ^ 2) * rexp (-5 * (x - 1) ^ 2)
        = rexp (-5 * (x - 0) ^ 2) ^ 2 * rexp (-10) := by
      rw [sq (rexp (-5 * (x - 0) ^ 2)), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have e3 : 4 * kk ^ 2 * (rexp (-5 * (x - -1) ^ 2) * rexp (-5 * (x - 1) ^ 2))
        = 4 / 25 * rexp (-5 * (x - 0) ^ 2) ^ 2 := by
      rw [e2]; linear_combination (4 * rexp (-5 * (x - 0) ^ 2) ^ 2) * ek
    rw [e3]
    have hP : hh 5 kk x = kk * (rexp (-5 * (x - -1) ^ 2) + rexp (-5 * (x - 1) ^ 2))
        + rexp (-5 * (x - 0) ^ 2) := by unfold hh; ring
    rw [hP]
    set P := kk * (rexp (-5 * (x - -1) ^ 2) + rexp (-5 * (x - 1) ^ 2))
    set E := rexp (-5 * (x - 0) ^ 2)
    have hPE : kk * E * (rexp (-5 * (x - -1) ^ 2) + rexp (-5 * (x - 1) ^ 2)) = E * P := by
      simp only [P]; ring
    rw [hPE]
    nlinarith [sq_nonneg (P - 2 / 3 * E), sq_nonneg E]
  have := H ℝ volume (gaussianReal 0 (1 / 40)) (mix (1 / 10)) (mix (1 / 10 + 1 / 40))
    ((-20 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) inferInstance inferInstance
    integral_id_gaussianReal
    (by
      intro u hu
      rw [covarianceBilin_real_self, variance_id_gaussianReal]
      have : 0 < u ^ 2 := by positivity
      have : (0 : ℝ) < ((1 / 40 : ℝ≥0) : ℝ) := by norm_num
      positivity)
    (by intro u v; simp; ring)
    ⟨1, by simp⟩
    (mix_smooth _) (mix_pos _ (by norm_num)) (mix_prob _ (by norm_num))
    ⟨0, 1, by
      rw [cp]
      have h0 : h2 5 kk 0 * hh 5 kk 0 - h1 5 kk 0 * h1 5 kk 0 > 0 := by
        rw [key_id]
        have e1 : kk * rexp (-5 * (0 - -1) ^ 2) = 1 / 5 := by
          unfold kk; rw [div_mul_eq_mul_div, ← Real.exp_add]; norm_num
        have e1' : kk * rexp (-5 * (0 - 1) ^ 2) = 1 / 5 := by
          unfold kk; rw [div_mul_eq_mul_div, ← Real.exp_add]; norm_num
        have hz : rexp (-5 * (0 - 0) ^ 2) = 1 := by norm_num
        have hH : hh 5 kk 0 = 7 / 5 := by unfold hh; rw [hz]; linear_combination e1 + e1'
        rw [hH, hz]
        nlinarith [e1, e1']
      have hp := hh_pos 5 kk 0 kk_pos
      have : 0 < (h2 5 kk 0 * hh 5 kk 0 - h1 5 kk 0 * h1 5 kk 0) / hh 5 kk 0 ^ 2 := by positivity
      linarith⟩
    (by
      intro x u
      rw [cp]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]
      have hp := hh_pos 5 kk x kk_pos
      have := pbound x
      have hd : (h2 5 kk x * hh 5 kk x - h1 5 kk x * h1 5 kk x) / hh 5 kk x ^ 2 ≤ 20 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      nlinarith [sq_nonneg u])
    (mix_smooth _) (mix_pos _ (by norm_num)) conv_eq 0 1
  rw [cq] at this
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul] at this
  -- q at 0 is below -20
  have m0 : 1 / 2 ≤ kk * rexp (-4) := by
    have e : kk * rexp (-4) = rexp 1 / 5 := by
      unfold kk; rw [div_mul_eq_mul_div, ← Real.exp_add]; norm_num
    rw [e]
    have := Real.exp_one_gt_d9
    linarith
  have hz : rexp (-4 * (0 - 0) ^ 2) = 1 := by norm_num
  have ea : rexp (-4 * (0 - -1) ^ 2) = rexp (-4) := by norm_num
  have eb : rexp (-4 * (0 - 1) ^ 2) = rexp (-4) := by norm_num
  have hH : hh 4 kk 0 = 1 + 2 * (kk * rexp (-4)) := by unfold hh; rw [hz, ea, eb]; ring
  have hK : h2 4 kk 0 * hh 4 kk 0 - h1 4 kk 0 * h1 4 kk 0
      = -8 * (1 + 2 * (kk * rexp (-4))) ^ 2
        + 64 * (2 * (kk * rexp (-4)) + 4 * (kk * rexp (-4)) ^ 2) := by
    rw [key_id, hH, hz, ea, eb]; ring
  rw [hK, hH] at this
  set m := kk * rexp (-4)
  have hpos : 0 < (1 + 2 * m) ^ 2 := by positivity
  have hlt : 20 * (1 + 2 * m) ^ 2 < -8 * (1 + 2 * m) ^ 2 + 64 * (2 * m + 4 * m ^ 2) := by
    nlinarith
  have : 20 < (-8 * (1 + 2 * m) ^ 2 + 64 * (2 * m + 4 * m ^ 2)) / (1 + 2 * m) ^ 2 := by
    rw [lt_div_iff₀ hpos]; linarith
  linarith
