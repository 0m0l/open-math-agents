import OMAStatements.S_mo_146805
import Mathlib

/-!
Proof of mo-146805 (the statement is TRUE).

Key analytic inputs: `dK1_dw` and `dU_dt`, the derivatives in `w` and in `t` of the Gaussian
integrals `∫ g(t w + x s) q(x) exp(-x^2/2) dx` for a merely continuous bounded `g` (the derivative
is moved onto the Gaussian kernel by a substitution, then dominated differentiation).

* `reduction` (proved): the left side equals `dualForm g n w a`, where `a` is the lower end of the
  set of `t` for which `x ↦ deriv g (t w + x s) exp(-x^2/2)` is integrable (s = sqrt(1-t^2));
  that set is an interval reaching up to 1 (`integrable_mono`), off it the inner integral is the
  junk value 0, on it Gaussian integration by parts in x applies (`ibp_x`).
* `dual_bound`: `|dualForm g n w a| ≤ 2 sqrt(2 pi) M ≤ 8 sqrt(pi) M`.
  Stein route: for a cut `[a, b]`, `b < 1`, the function `h(w) = ∫_a^b t^n / s * K(t,w) dt` solves
  `h' = w h + r` with `|r| ≤ 2 sqrt(2 pi) M` (`kernel_ode_aux`, proved from `dK1_dw` (proved) and
  `dU_dt` (proved); `r_bound`, proved); a
  bounded solution of that equation has `|w h(w)| ≤ sup |r|` (`stein_bound`, proved); then `b → 1`.
-/

namespace OMA.P_mo_146805

open MeasureTheory

/-- The form of the left side after integrating by parts in `x`, with the `t`-range cut to
`[a, 1]`. -/
noncomputable def dualForm (g : ℝ → ℝ) (n : ℕ) (w a : ℝ) : ℝ :=
  w * ∫ t in a..1, t ^ n / Real.sqrt (1 - t ^ 2) *
    ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * x * Real.exp (-x ^ 2 / 2)

lemma alg_gauss (A Bq u d : ℝ) (hA : A < Bq) :
    A * (u + d) ^ 2 - Bq * u ^ 2 ≤ (A * d) ^ 2 / (Bq - A) + A * d ^ 2 := by
  have hpos : 0 < Bq - A := by linarith
  have : A * (u + d) ^ 2 - Bq * u ^ 2 - A * d ^ 2 ≤ (A * d) ^ 2 / (Bq - A) := by
    rw [le_div_iff₀ hpos]
    nlinarith [sq_nonneg ((Bq - A) * u - A * d)]
  linarith

/-- PROVED (piece of `reduction`): Gaussian integrability passes from a wider to a narrower
Gaussian weight (any centres). -/
lemma integrable_mono (D : ℝ → ℝ) (hD : Measurable D) (c1 s1 c2 s2 : ℝ) (h2 : 0 < s2)
    (h12 : s2 < s1) (h : Integrable (fun x : ℝ => D (c1 + x * s1) * Real.exp (-x ^ 2 / 2))) :
    Integrable (fun x : ℝ => D (c2 + x * s2) * Real.exp (-x ^ 2 / 2)) := by
  have hs1 : 0 < s1 := h2.trans h12
  have e1 : Integrable (fun y : ℝ => D y * Real.exp (-((y - c1) / s1) ^ 2 / 2)) := by
    have := (h.comp_mul_right' (inv_ne_zero hs1.ne')).comp_sub_right c1
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    show D (c1 + (y - c1) * s1⁻¹ * s1) * Real.exp (-((y - c1) * s1⁻¹) ^ 2 / 2) = _
    have h3 : c1 + (y - c1) * s1⁻¹ * s1 = y := by
      rw [inv_mul_cancel_right₀ hs1.ne']
      ring
    rw [h3]
    simp only [div_eq_mul_inv]
  have hAB : (s1⁻¹) ^ 2 < (s2⁻¹) ^ 2 :=
    pow_lt_pow_left₀ ((inv_lt_inv₀ hs1 h2).2 h12) (inv_nonneg.2 hs1.le) two_ne_zero
  set L : ℝ := ((s1⁻¹) ^ 2 * (c2 - c1)) ^ 2 / ((s2⁻¹) ^ 2 - (s1⁻¹) ^ 2) +
    (s1⁻¹) ^ 2 * (c2 - c1) ^ 2 with hL
  have e2 : Integrable (fun y : ℝ => D y * Real.exp (-((y - c2) / s2) ^ 2 / 2)) := by
    refine (e1.norm.const_mul (Real.exp (L / 2))).mono'
      (hD.mul (by fun_prop)).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    show ‖D y * Real.exp (-((y - c2) / s2) ^ 2 / 2)‖ ≤
      Real.exp (L / 2) * ‖D y * Real.exp (-((y - c1) / s1) ^ 2 / 2)‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _), mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
    have := alg_gauss ((s1⁻¹) ^ 2) ((s2⁻¹) ^ 2) (y - c2) (c2 - c1) hAB
    have i1 : ((y - c1) / s1) ^ 2 = (s1⁻¹) ^ 2 * ((y - c2) + (c2 - c1)) ^ 2 := by ring
    have i2 : ((y - c2) / s2) ^ 2 = (s2⁻¹) ^ 2 * (y - c2) ^ 2 := by ring
    rw [i1, i2]
    linarith
  have := (e2.comp_add_right c2).comp_mul_right' h2.ne'
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  show D (x * s2 + c2) * Real.exp (-((x * s2 + c2 - c2) / s2) ^ 2 / 2) = _
  have h3 : (x * s2 + c2 - c2) / s2 = x := by
    rw [add_sub_cancel_right, mul_div_assoc, div_self h2.ne', mul_one]
  rw [h3, add_comm]

lemma integral_abs_mul_gauss : ∫ x : ℝ, |x| * Real.exp (-x ^ 2 / 2) = 2 := by
  have h1 : ∀ x : ℝ, |x| * Real.exp (-x ^ 2 / 2) = (fun y : ℝ => y * Real.exp (-y ^ 2 / 2)) |x| := by
    intro x
    simp only [sq_abs]
  simp_rw [h1]
  rw [integral_comp_abs (f := fun y : ℝ => y * Real.exp (-y ^ 2 / 2))]
  have hint : Integrable (fun y : ℝ => y * Real.exp (-y ^ 2 / 2)) := by
    have := integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    show y * Real.exp (-(1 / 2) * y ^ 2) = y * Real.exp (-y ^ 2 / 2)
    congr 2
    ring
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun y : ℝ => -Real.exp (-y ^ 2 / 2))
      (x * Real.exp (-x ^ 2 / 2)) x := by
    intro x _
    have h0 : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
      have := ((hasDerivAt_pow 2 x).neg).div_const 2
      exact this.congr_deriv (by simp; ring)
    have h' : HasDerivAt (fun y : ℝ => -Real.exp (-y ^ 2 / 2))
        (-(Real.exp (-x ^ 2 / 2) * -x)) x := ((Real.hasDerivAt_exp _).comp x h0).neg
    exact h'.congr_deriv (by ring)
  have ht : Filter.Tendsto (fun y : ℝ => -Real.exp (-y ^ 2 / 2)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun y : ℝ => -y ^ 2 / 2) Filter.atTop Filter.atBot := by
      have : Filter.Tendsto (fun y : ℝ => y ^ 2 / 2) Filter.atTop Filter.atTop :=
        (Filter.tendsto_pow_atTop (by norm_num)).atTop_div_const (by norm_num)
      have h2 := Filter.tendsto_neg_atTop_atBot.comp this
      refine h2.congr fun y => ?_
      simp [neg_div]
    have := (Real.tendsto_exp_atBot.comp h0).neg
    simpa using this
  have hc : ContinuousWithinAt (fun y : ℝ => -Real.exp (-y ^ 2 / 2)) (Set.Ici 0) 0 := by
    apply Continuous.continuousWithinAt
    fun_prop
  have := integral_Ioi_of_hasDerivAt_of_tendsto hc hd hint.integrableOn ht
  rw [this]
  norm_num

lemma inner_bound (g : ℝ → ℝ) (M : ℝ) (hM : ∀ x, |g x| ≤ M) (c s : ℝ) :
    |∫ x : ℝ, g (c + x * s) * x * Real.exp (-x ^ 2 / 2)| ≤ 2 * M := by
  have hint : Integrable (fun x : ℝ => M * (|x| * Real.exp (-x ^ 2 / 2))) := by
    refine Integrable.const_mul ?_ M
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_abs_mul_gauss]
    norm_num
  have h := norm_integral_le_of_norm_le hint (f := fun x : ℝ => g (c + x * s) * x * Real.exp (-x ^ 2 / 2))
    (Filter.Eventually.of_forall fun x => by
      show ‖g (c + x * s) * x * Real.exp (-x ^ 2 / 2)‖ ≤ M * (|x| * Real.exp (-x ^ 2 / 2))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
      exact mul_le_mul_of_nonneg_right (hM _) (by positivity))
  rw [integral_const_mul, integral_abs_mul_gauss, Real.norm_eq_abs] at h
  linarith

lemma arcsin_integral (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 2)) volume a b ∧
      ∫ t in a..b, 1 / Real.sqrt (1 - t ^ 2) ≤ Real.pi / 2 := by
  have hd : ∀ x ∈ Set.Ioo a b, HasDerivAt Real.arcsin (1 / Real.sqrt (1 - x ^ 2)) x := by
    intro x hx
    exact Real.hasDerivAt_arcsin (by linarith [hx.1]) (ne_of_lt (lt_of_lt_of_le hx.2 hb1))
  have hc : ContinuousOn Real.arcsin (Set.Icc a b) := Real.continuous_arcsin.continuousOn
  have hi : IntervalIntegrable (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 2)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact intervalIntegral.integrableOn_deriv_of_nonneg hc hd (fun x _ => by positivity)
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd hi]
  have h1 := Real.arcsin_nonneg.2 ha
  have h2 := Real.arcsin_le_pi_div_two b
  linarith

/-- PROVED: crude first-order bound of the `t`-integral over any `[a, b] ⊆ [0, 1]`. -/
lemma int_bound (g : ℝ → ℝ) (M : ℝ) (hM : ∀ x, |g x| ≤ M)
    (n : ℕ) (w a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    |∫ t in a..b, t ^ n / Real.sqrt (1 - t ^ 2) *
      ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * x * Real.exp (-x ^ 2 / 2)| ≤
      2 * M * (Real.pi / 2) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  obtain ⟨hi, hle⟩ := arcsin_integral a b ha hab hb1
  have hb : ‖∫ t in a..b, t ^ n / Real.sqrt (1 - t ^ 2) *
      ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * x * Real.exp (-x ^ 2 / 2)‖ ≤
      ∫ t in a..b, (2 * M) * (1 / Real.sqrt (1 - t ^ 2)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ (hi.const_mul _)
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht0 : 0 ≤ t := le_trans ha ht.1.le
    have h1 : |t ^ n / Real.sqrt (1 - t ^ 2)| ≤ 1 / Real.sqrt (1 - t ^ 2) := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (pow_le_one₀ ht0 (ht.2.trans hb1)) (Real.sqrt_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, mul_comm (2 * M)]
    exact mul_le_mul h1 (inner_bound g M hM _ _) (abs_nonneg _) (by positivity)
  rw [intervalIntegral.integral_const_mul, Real.norm_eq_abs] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hle (by positivity))

/-- PROVED (piece of `reduction`): Gaussian integration by parts in `x`, when the integrand with
`deriv g` is integrable. -/
lemma ibp_x (g : ℝ → ℝ) (hg : Differentiable ℝ g) (M : ℝ) (hM : ∀ x, |g x| ≤ M) (c s : ℝ)
    (hs : s ≠ 0)
    (hint : Integrable (fun x : ℝ => deriv g (c + x * s) * Real.exp (-x ^ 2 / 2))) :
    ∫ x : ℝ, deriv g (c + x * s) * Real.exp (-x ^ 2 / 2) =
      1 / s * ∫ x : ℝ, g (c + x * s) * x * Real.exp (-x ^ 2 / 2) := by
  have hgc : Continuous g := hg.continuous
  have hu : ∀ x : ℝ, HasDerivAt (fun x : ℝ => g (c + x * s)) (deriv g (c + x * s) * s) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => c + x * s) s x := by
      simpa using ((hasDerivAt_id x).mul_const s).const_add c
    exact (hg (c + x * s)).hasDerivAt.comp x h1
  have hv : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2 / 2))
      (-(x * Real.exp (-x ^ 2 / 2))) x := by
    intro x
    have h0 : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
      have := ((hasDerivAt_pow 2 x).neg).div_const 2
      exact this.congr_deriv (by simp; ring)
    exact ((Real.hasDerivAt_exp _).comp x h0).congr_deriv (by ring)
  have hxe : Integrable (fun x : ℝ => M * (|x| * Real.exp (-x ^ 2 / 2))) := by
    refine Integrable.const_mul ?_ M
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_abs_mul_gauss]
    norm_num
  have he : Integrable (fun x : ℝ => M * Real.exp (-x ^ 2 / 2)) := by
    refine Integrable.const_mul ?_ M
    have := integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    show Real.exp (-(1 / 2) * y ^ 2) = Real.exp (-y ^ 2 / 2)
    congr 1
    ring
  have huv' : Integrable ((fun x : ℝ => g (c + x * s)) *
      fun x : ℝ => -(x * Real.exp (-x ^ 2 / 2))) := by
    refine hxe.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    show ‖g (c + x * s) * -(x * Real.exp (-x ^ 2 / 2))‖ ≤ M * (|x| * Real.exp (-x ^ 2 / 2))
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
  have huv : Integrable ((fun x : ℝ => g (c + x * s)) * fun x : ℝ => Real.exp (-x ^ 2 / 2)) := by
    refine he.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    show ‖g (c + x * s) * Real.exp (-x ^ 2 / 2)‖ ≤ M * Real.exp (-x ^ 2 / 2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
  have hu'v : Integrable ((fun x : ℝ => deriv g (c + x * s) * s) *
      fun x : ℝ => Real.exp (-x ^ 2 / 2)) := by
    refine (hint.mul_const s).congr (Filter.Eventually.of_forall fun x => ?_)
    show deriv g (c + x * s) * Real.exp (-x ^ 2 / 2) * s =
      deriv g (c + x * s) * s * Real.exp (-x ^ 2 / 2)
    ring
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hu x) (fun x _ => hv x)
    huv' hu'v huv
  have e1 : ∫ x : ℝ, g (c + x * s) * -(x * Real.exp (-x ^ 2 / 2)) =
      -∫ x : ℝ, g (c + x * s) * x * Real.exp (-x ^ 2 / 2) := by
    rw [← integral_neg]
    congr 1
    funext x
    ring
  have e2 : ∫ x : ℝ, deriv g (c + x * s) * s * Real.exp (-x ^ 2 / 2) =
      s * ∫ x : ℝ, deriv g (c + x * s) * Real.exp (-x ^ 2 / 2) := by
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  rw [e1, e2] at key
  have key' : ∫ x : ℝ, g (c + x * s) * x * Real.exp (-x ^ 2 / 2) =
      s * ∫ x : ℝ, deriv g (c + x * s) * Real.exp (-x ^ 2 / 2) := by linarith
  rw [key', one_div, inv_mul_cancel_left₀ hs]

/-- PROVED, former open lemma 1 (bookkeeping): junk value zero, or the integration-by-parts form on the
integrability interval `[a, 1]`. -/
lemma reduction (g : ℝ → ℝ) (hg : Differentiable ℝ g) (M : ℝ) (hM : ∀ x, |g x| ≤ M)
    (n : ℕ) (w : ℝ) :
    (w * ∫ t in (0 : ℝ)..1, ∫ x : ℝ,
        t ^ n * deriv g (t * w + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2)) = 0 ∨
      ∃ a ∈ Set.Icc (0 : ℝ) 1,
        (w * ∫ t in (0 : ℝ)..1, ∫ x : ℝ,
          t ^ n * deriv g (t * w + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2)) =
          dualForm g n w a := by
  right
  let P : ℝ → Prop := fun t => Integrable (fun x : ℝ =>
    deriv g (t * w + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2))
  let T : Set ℝ := {t | 0 ≤ t ∧ t < 1 ∧ P t} ∪ {1}
  have hT1 : (1 : ℝ) ∈ T := Or.inr rfl
  have hlow : ∀ t ∈ T, (0 : ℝ) ≤ t := by
    rintro t (⟨h0, _, _⟩ | h)
    · exact h0
    · rw [Set.mem_singleton_iff] at h
      rw [h]
      exact zero_le_one
  have hbdd : BddBelow T := ⟨0, hlow⟩
  have ha0 : 0 ≤ sInf T := le_csInf ⟨1, hT1⟩ hlow
  have ha1 : sInf T ≤ 1 := csInf_le hbdd hT1
  refine ⟨sInf T, ⟨ha0, ha1⟩, ?_⟩
  unfold dualForm
  congr 1
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le ha1]
  rw [← Set.inter_eq_right.2 (Set.Ioc_subset_Ioc_left ha0), ← setIntegral_indicator measurableSet_Ioc]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  have h1 : ∀ᵐ t : ℝ, t ≠ sInf T := by
    rw [ae_iff]
    simp
  have h2 : ∀ᵐ t : ℝ, t ≠ 1 := by
    rw [ae_iff]
    simp
  filter_upwards [h1, h2] with t hta ht1 htm
  obtain ⟨ht0, htle⟩ := htm
  have htlt : t < 1 := lt_of_le_of_ne htle ht1
  have hspos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  rcases lt_or_gt_of_ne hta with hlt | hgt
  · rw [Set.indicator_of_notMem (fun h : t ∈ Set.Ioc (sInf T) 1 => absurd h.1 (not_lt.2 hlt.le))]
    have hnP : ¬ P t := fun hP =>
      absurd (csInf_le hbdd (show t ∈ T from Or.inl ⟨ht0.le, htlt, hP⟩)) (not_le.2 hlt)
    apply integral_undef
    intro hI
    apply hnP
    have hc := hI.const_mul ((t ^ n)⁻¹)
    refine hc.congr (Filter.Eventually.of_forall fun x => ?_)
    show (t ^ n)⁻¹ * (t ^ n * deriv g (t * w + x * Real.sqrt (1 - t ^ 2)) *
      Real.exp (-x ^ 2 / 2)) = deriv g (t * w + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2)
    have hne : t ^ n ≠ 0 := pow_ne_zero n ht0.ne'
    rw [mul_assoc, inv_mul_cancel_left₀ hne]
  · rw [Set.indicator_of_mem (show t ∈ Set.Ioc (sInf T) 1 from ⟨hgt, htle⟩)]
    obtain ⟨t1, ht1T, ht1lt⟩ := exists_lt_of_csInf_lt ⟨1, hT1⟩ hgt
    have hP : P t := by
      rcases ht1T with ⟨h0, h1, hP1⟩ | h
      · have hs : Real.sqrt (1 - t ^ 2) < Real.sqrt (1 - t1 ^ 2) :=
          Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
        exact integrable_mono (deriv g) (measurable_deriv g) (t1 * w) _ (t * w) _ hspos hs hP1
      · rw [Set.mem_singleton_iff] at h
        linarith
    have e : ∫ x : ℝ, t ^ n * deriv g (t * w + x * Real.sqrt (1 - t ^ 2)) *
        Real.exp (-x ^ 2 / 2) = t ^ n * ∫ x : ℝ,
        deriv g (t * w + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2) := by
      rw [← integral_const_mul]
      congr 1
      funext x
      ring
    rw [e, ibp_x g hg M hM (t * w) _ hspos.ne' hP]
    ring

/-- PROVED (for the shorter Stein route, see progress.txt): a bounded solution of
`h' = w h + r` with `|r| ≤ B` satisfies `w h(w) ≤ B` for `w > 0`. -/
lemma stein_pos (h r : ℝ → ℝ) (B C : ℝ) (hd : ∀ x, HasDerivAt h (x * h x + r x) x)
    (hr : ∀ x, |r x| ≤ B) (hb : ∀ x, |h x| ≤ C) (w : ℝ) (hw : 0 < w) : w * h w ≤ B := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hr 0)
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hb 0)
  set q : ℝ → ℝ := fun x => (h x - B / x) * Real.exp (-x ^ 2 / 2) with hq
  have hqd : ∀ x : ℝ, 0 < x → HasDerivAt q
      ((r x + B + B / x ^ 2) * Real.exp (-x ^ 2 / 2)) x := by
    intro x hx
    have h0 : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
      have := ((hasDerivAt_pow 2 x).neg).div_const 2
      exact this.congr_deriv (by simp; ring)
    have h1 := (Real.hasDerivAt_exp _).comp x h0
    have h2 : HasDerivAt (fun y : ℝ => B / y) (-B / x ^ 2) x := by
      have := (hasDerivAt_inv hx.ne').const_mul B
      refine (this.congr_deriv (by ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => ?_)
      show B / y = B * y⁻¹
      ring
    have h3 := ((hd x).sub h2).mul h1
    refine h3.congr_deriv ?_
    simp only [Function.comp, Pi.sub_apply]
    field_simp
    ring
  have hmono : MonotoneOn q (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx => (hqd x hx).continuousAt.continuousWithinAt)
      (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Ioi] at hx
      exact (hqd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi] at hx
      rw [(hqd x hx).deriv]
      have := abs_le.1 (hr x)
      have hx' : 0 < x := hx
      have : 0 ≤ B / x ^ 2 := by positivity
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have ht : Filter.Tendsto (fun y : ℝ => Real.exp (-y ^ 2 / 2)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun y : ℝ => -y ^ 2 / 2) Filter.atTop Filter.atBot := by
      have : Filter.Tendsto (fun y : ℝ => y ^ 2 / 2) Filter.atTop Filter.atTop :=
        (Filter.tendsto_pow_atTop (by norm_num)).atTop_div_const (by norm_num)
      have h2 := Filter.tendsto_neg_atTop_atBot.comp this
      refine h2.congr fun y => ?_
      simp [neg_div]
    exact Real.tendsto_exp_atBot.comp h0
  have hq0 : Filter.Tendsto q Filter.atTop (nhds 0) := by
    have hb2 : Filter.Tendsto (fun y : ℝ => (C + B) * Real.exp (-y ^ 2 / 2)) Filter.atTop
        (nhds 0) := by simpa using ht.const_mul (C + B)
    refine squeeze_zero_norm' ?_ hb2
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
    rw [hq]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h5 : |B / y| ≤ B := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_self hB hy
    calc |h y - B / y| ≤ |h y| + |B / y| := abs_sub _ _
      _ ≤ C + B := add_le_add (hb y) h5
  have hle : q w ≤ 0 := by
    refine ge_of_tendsto hq0 ?_
    filter_upwards [Filter.eventually_ge_atTop w] with y hy
    exact hmono hw (lt_of_lt_of_le hw hy) hy
  have h6 : h w - B / w ≤ 0 := by
    by_contra hcon
    rw [not_le] at hcon
    have : 0 < q w := mul_pos hcon (Real.exp_pos _)
    linarith
  have h7 : w * (h w - B / w) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw.le h6
  have h8 : w * (h w - B / w) = w * h w - B := by
    field_simp
  linarith

/-- PROVED: two-sided version of `stein_pos` for all real `w`. -/
lemma stein_bound (h r : ℝ → ℝ) (B C : ℝ) (hd : ∀ x, HasDerivAt h (x * h x + r x) x)
    (hr : ∀ x, |r x| ≤ B) (hb : ∀ x, |h x| ≤ C) (w : ℝ) : |w * h w| ≤ B := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hr 0)
  have hneg : ∀ x, HasDerivAt (fun y => -h y) (x * (-h x) + (-r x)) x := fun x =>
    ((hd x).neg).congr_deriv (by ring)
  have hrefl : ∀ x, HasDerivAt (fun y => -h (-y)) (x * (-h (-x)) + r (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
    have h2 := ((hd (-x)).comp x h1).neg
    exact h2.congr_deriv (by ring)
  have hrefl2 : ∀ x, HasDerivAt (fun y => h (-y)) (x * (h (-x)) + (-r (-x))) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
    have h2 := ((hd (-x)).comp x h1)
    exact h2.congr_deriv (by ring)
  rcases lt_trichotomy w 0 with hw | hw | hw
  · have a1 := stein_pos (fun y => -h (-y)) (fun y => r (-y)) B C hrefl (fun x => hr _)
      (fun x => by simpa using hb (-x)) (-w) (by linarith)
    have a2 := stein_pos (fun y => h (-y)) (fun y => -r (-y)) B C hrefl2
      (fun x => by simpa using hr (-x)) (fun x => hb _) (-w) (by linarith)
    simp only [neg_neg] at a1 a2
    rw [abs_le]
    constructor <;> linarith
  · rw [hw, zero_mul, abs_zero]
    exact hB
  · have a1 := stein_pos h r B C hd hr hb w hw
    have a2 := stein_pos (fun y => -h y) (fun y => -r y) B C hneg
      (fun x => by simpa using hr x) (fun x => by simpa using hb x) w hw
    rw [abs_le]
    constructor <;> linarith

lemma gauss_int : ∫ x : ℝ, Real.exp (-x ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
  have h := integral_gaussian (1 / 2)
  have e : (fun x : ℝ => Real.exp (-x ^ 2 / 2)) = fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2) := by
    funext x
    congr 1
    ring
  rw [e, h]
  congr 1
  ring

/-- PROVED: `|u(t,w)| ≤ sqrt(2 pi) M` for `u = ∫ g(c + x s) e^(-x^2/2) dx`. -/
lemma u_bound (g : ℝ → ℝ) (M : ℝ) (hM : ∀ x, |g x| ≤ M) (c s : ℝ) :
    |∫ x : ℝ, g (c + x * s) * Real.exp (-x ^ 2 / 2)| ≤ Real.sqrt (2 * Real.pi) * M := by
  have hint : Integrable (fun x : ℝ => M * Real.exp (-x ^ 2 / 2)) := by
    refine Integrable.const_mul ?_ M
    refine Integrable.of_integral_ne_zero ?_
    rw [gauss_int]
    positivity
  have h := norm_integral_le_of_norm_le hint (f := fun x : ℝ => g (c + x * s) * Real.exp (-x ^ 2 / 2))
    (Filter.Eventually.of_forall fun x => by
      show ‖g (c + x * s) * Real.exp (-x ^ 2 / 2)‖ ≤ M * Real.exp (-x ^ 2 / 2)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hM _) (by positivity))
  rw [integral_const_mul, gauss_int, Real.norm_eq_abs] at h
  linarith

/-- PROVED: the bound on the right side `r` of the Stein equation. -/
lemma r_bound (g : ℝ → ℝ) (M : ℝ) (hM : ∀ x, |g x| ≤ M) (m : ℕ) (a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) (w : ℝ) :
    |((m + 1 : ℕ) : ℝ) * (∫ t in a..b, t ^ m *
          ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2)) -
        b ^ (m + 1) * (∫ x : ℝ, g (b * w + x * Real.sqrt (1 - b ^ 2)) * Real.exp (-x ^ 2 / 2)) +
        a ^ (m + 1) * (∫ x : ℝ, g (a * w + x * Real.sqrt (1 - a ^ 2)) * Real.exp (-x ^ 2 / 2))| ≤
      2 * Real.sqrt (2 * Real.pi) * M := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hb0 : 0 ≤ b := ha.trans hab
  set c0 : ℝ := Real.sqrt (2 * Real.pi) * M with hc0
  have hc0n : 0 ≤ c0 := by positivity
  have h1 : ‖∫ t in a..b, t ^ m *
      ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2)‖ ≤
      ∫ t in a..b, t ^ m * c0 := by
    refine intervalIntegral.norm_integral_le_of_norm_le hab ?_
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht0 : 0 ≤ t := le_trans ha ht.1.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht0 _)]
    exact mul_le_mul_of_nonneg_left (u_bound g M hM _ _) (pow_nonneg ht0 _)
  rw [intervalIntegral.integral_mul_const, integral_pow, Real.norm_eq_abs] at h1
  have hA : |((m + 1 : ℕ) : ℝ) * (∫ t in a..b, t ^ m *
      ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2))| ≤
      c0 * (b ^ (m + 1) - a ^ (m + 1)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (m + 1) : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
    refine h2.trans (le_of_eq ?_)
    push_cast
    field_simp
  have hB : |b ^ (m + 1) * (∫ x : ℝ, g (b * w + x * Real.sqrt (1 - b ^ 2)) *
      Real.exp (-x ^ 2 / 2))| ≤ b ^ (m + 1) * c0 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hb0 _)]
    exact mul_le_mul_of_nonneg_left (u_bound g M hM _ _) (pow_nonneg hb0 _)
  have hC : |a ^ (m + 1) * (∫ x : ℝ, g (a * w + x * Real.sqrt (1 - a ^ 2)) *
      Real.exp (-x ^ 2 / 2))| ≤ a ^ (m + 1) * c0 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg ha _)]
    exact mul_le_mul_of_nonneg_left (u_bound g M hM _ _) (pow_nonneg ha _)
  have hb1 : b ^ (m + 1) * c0 ≤ 1 * c0 := mul_le_mul_of_nonneg_right (pow_le_one₀ hb0 hb) hc0n
  have h3 := abs_add_three (((m + 1 : ℕ) : ℝ) * (∫ t in a..b, t ^ m *
      ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2)))
    (-(b ^ (m + 1) * (∫ x : ℝ, g (b * w + x * Real.sqrt (1 - b ^ 2)) * Real.exp (-x ^ 2 / 2))))
    (a ^ (m + 1) * (∫ x : ℝ, g (a * w + x * Real.sqrt (1 - a ^ 2)) * Real.exp (-x ^ 2 / 2)))
  rw [abs_neg, ← sub_eq_add_neg] at h3
  have h4 : 2 * Real.sqrt (2 * Real.pi) * M = 2 * c0 := by rw [hc0]; ring
  rw [h4]
  linarith

/-- PROVED, lemma B (measurability in `t`): the `t`-integrand is interval integrable on `[a, 1]`
(it is continuous in `t` on `[0, 1)` and bounded by `2 M / sqrt(1 - t^2)`). -/
lemma integrable_t (g : ℝ → ℝ) (hg : Continuous g) (M : ℝ) (hM : ∀ x, |g x| ≤ M)
    (n : ℕ) (w a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t : ℝ => t ^ n / Real.sqrt (1 - t ^ 2) *
      ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * x * Real.exp (-x ^ 2 / 2)) volume a 1 := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  obtain ⟨hi, -⟩ := arcsin_integral a 1 ha.1 ha.2 le_rfl
  have hK : StronglyMeasurable (fun t : ℝ =>
      ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * x * Real.exp (-x ^ 2 / 2)) :=
    (Continuous.stronglyMeasurable (f := fun p : ℝ × ℝ =>
      g (p.1 * w + p.2 * Real.sqrt (1 - p.1 ^ 2)) * p.2 * Real.exp (-p.2 ^ 2 / 2))
      (by fun_prop)).integral_prod_right'
  have hpre : Measurable (fun t : ℝ => t ^ n / Real.sqrt (1 - t ^ 2)) := by fun_prop
  refine (hi.const_mul (2 * M)).mono_fun' (hpre.stronglyMeasurable.mul hK).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall fun t ht => ?_)
  rw [Set.uIoc_of_le ha.2] at ht
  have ht0 : 0 ≤ t := le_trans ha.1 ht.1.le
  have h1 : |t ^ n / Real.sqrt (1 - t ^ 2)| ≤ 1 / Real.sqrt (1 - t ^ 2) := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (pow_le_one₀ ht0 ht.2) (Real.sqrt_nonneg _)
  show ‖t ^ n / Real.sqrt (1 - t ^ 2) *
      ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * x * Real.exp (-x ^ 2 / 2)‖ ≤
    2 * M * (1 / Real.sqrt (1 - t ^ 2))
  rw [Real.norm_eq_abs, abs_mul, mul_comm (2 * M)]
  exact mul_le_mul h1 (inner_bound g M hM _ _) (abs_nonneg _) (by positivity)

lemma gI0 : Integrable (fun x : ℝ => Real.exp (-x ^ 2 / 2)) :=
  Integrable.of_integral_ne_zero (by rw [gauss_int]; positivity)

lemma gI1 : Integrable (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) := by
  have := integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
  refine this.congr (Filter.Eventually.of_forall fun y => ?_)
  show y * Real.exp (-(1 / 2) * y ^ 2) = y * Real.exp (-y ^ 2 / 2)
  congr 2
  ring

lemma gI2 : Integrable (fun x : ℝ => (x ^ 2 - 1) * Real.exp (-x ^ 2 / 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 2) (by norm_num)
  have h' : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-x ^ 2 / 2)) := by
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    show y ^ (2 : ℝ) * Real.exp (-(1 / 2) * y ^ 2) = y ^ 2 * Real.exp (-y ^ 2 / 2)
    rw [Real.rpow_two]
    congr 2
    ring
  refine (h'.sub gI0).congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [Pi.sub_apply]
  ring

/-- PROVED: continuity in `t` of the Gaussian integrals with a weight `q`. -/
lemma Kq_cont (g : ℝ → ℝ) (hg : Continuous g) (M : ℝ) (hM : ∀ x, |g x| ≤ M) (q : ℝ → ℝ)
    (hq : Continuous q) (hqi : Integrable (fun x : ℝ => q x * Real.exp (-x ^ 2 / 2))) (w : ℝ) :
    Continuous (fun t : ℝ =>
      ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * (q x * Real.exp (-x ^ 2 / 2))) := by
  refine continuous_of_dominated (bound := fun x => M * ‖q x * Real.exp (-x ^ 2 / 2)‖)
    (fun t => (by fun_prop : Continuous fun x : ℝ =>
      g (t * w + x * Real.sqrt (1 - t ^ 2)) * (q x * Real.exp (-x ^ 2 / 2))).aestronglyMeasurable)
    (fun t => Filter.Eventually.of_forall fun x => ?_) (hqi.norm.const_mul M)
    (Filter.Eventually.of_forall fun x => by fun_prop)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)

/-- PROVED: bound for the Gaussian integrals with a weight `q`. -/
lemma Kq_bound (g : ℝ → ℝ) (M : ℝ) (hM : ∀ x, |g x| ≤ M) (q : ℝ → ℝ)
    (hqi : Integrable (fun x : ℝ => q x * Real.exp (-x ^ 2 / 2))) (c s : ℝ) :
    ‖∫ x : ℝ, g (c + x * s) * (q x * Real.exp (-x ^ 2 / 2))‖ ≤
      M * ∫ x : ℝ, ‖q x * Real.exp (-x ^ 2 / 2)‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hqi.norm.const_mul M) (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)

lemma gauss_poly_bound (u : ℝ) : |(u ^ 2 - 1) * Real.exp (-u ^ 2 / 2)| ≤ 8 * (1 + u ^ 2)⁻¹ := by
  have hq := Real.quadratic_le_exp_of_nonneg (x := u ^ 2 / 2) (by positivity)
  have he : Real.exp (-u ^ 2 / 2) = (Real.exp (u ^ 2 / 2))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  have hpos : 0 < Real.exp (u ^ 2 / 2) := Real.exp_pos _
  rw [abs_mul, abs_of_pos (Real.exp_pos _), he, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ hpos (by positivity)]
  have h1 : |u ^ 2 - 1| ≤ u ^ 2 + 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg u]
  have h2 : 0 ≤ u ^ 2 := sq_nonneg u
  nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 + u ^ 2), sq_nonneg (u ^ 2)]

lemma shift_bound (x c c0 : ℝ) (h : |c - c0| ≤ 1) :
    (1 + (x - c) ^ 2)⁻¹ ≤ 3 * (1 + (x - c0) ^ 2)⁻¹ := by
  have h1 := abs_le.1 h
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (x - c - (c - c0)), sq_nonneg (x - c + (c - c0)), sq_nonneg (c - c0)]

/-- PROVED, lemma A1: derivative in `w` of the first-moment integral (differentiate the Gaussian
kernel after the substitution `y = t w + x s`; `g` is only continuous). -/
lemma dK1_dw (g : ℝ → ℝ) (hg : Continuous g) (M : ℝ) (hM : ∀ x, |g x| ≤ M) (t w : ℝ)
    (ht : |t| < 1) :
    HasDerivAt (fun w : ℝ =>
        ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * (x * Real.exp (-x ^ 2 / 2)))
      (t / Real.sqrt (1 - t ^ 2) *
        ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * ((x ^ 2 - 1) * Real.exp (-x ^ 2 / 2))) w := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hs : 0 < Real.sqrt (1 - t ^ 2) := by
    have := abs_lt.1 ht
    exact Real.sqrt_pos.2 (by nlinarith)
  generalize Real.sqrt (1 - t ^ 2) = s at hs ⊢
  have hshift : ∀ (ψ : ℝ → ℝ) (w : ℝ), ∫ x : ℝ, g (t * w + x * s) * ψ x =
      ∫ x : ℝ, g (x * s) * ψ (x - t / s * w) := by
    intro ψ w
    have h1 := integral_sub_right_eq_self (μ := volume)
      (fun x : ℝ => g (t * w + x * s) * ψ x) (t / s * w)
    rw [← h1]
    congr 1
    funext x
    have h2 : t * w + (x - t / s * w) * s = x * s := by
      field_simp
      ring
    rw [h2]
  have e1 : (fun w : ℝ => ∫ x : ℝ, g (t * w + x * s) * (x * Real.exp (-x ^ 2 / 2))) =
      fun w : ℝ => ∫ x : ℝ, g (x * s) *
        ((x - t / s * w) * Real.exp (-(x - t / s * w) ^ 2 / 2)) := by
    funext w
    exact hshift (fun x => x * Real.exp (-x ^ 2 / 2)) w
  have e2 : ∫ x : ℝ, g (t * w + x * s) * ((x ^ 2 - 1) * Real.exp (-x ^ 2 / 2)) =
      ∫ x : ℝ, g (x * s) *
        (((x - t / s * w) ^ 2 - 1) * Real.exp (-(x - t / s * w) ^ 2 / 2)) :=
    hshift (fun x => (x ^ 2 - 1) * Real.exp (-x ^ 2 / 2)) w
  rw [e1, e2]
  have hε : (0 : ℝ) < 1 / (|t / s| + 1) := by positivity
  have hψ : ∀ u : ℝ, HasDerivAt (fun u : ℝ => u * Real.exp (-u ^ 2 / 2))
      ((1 - u ^ 2) * Real.exp (-u ^ 2 / 2)) u := by
    intro u
    have h0 : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-u) u := by
      have := ((hasDerivAt_pow 2 u).neg).div_const 2
      exact this.congr_deriv (by simp; ring)
    have h1 := (hasDerivAt_id u).mul ((Real.hasDerivAt_exp _).comp u h0)
    exact h1.congr_deriv (by simp only [id, Function.comp]; ring)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (w : ℝ) (x : ℝ) => g (x * s) *
      ((x - t / s * w) * Real.exp (-(x - t / s * w) ^ 2 / 2)))
    (F' := fun (w : ℝ) (x : ℝ) => g (x * s) * (t / s *
      (((x - t / s * w) ^ 2 - 1) * Real.exp (-(x - t / s * w) ^ 2 / 2))))
    (x₀ := w) (bound := fun x => M * (|t / s| * (24 * (1 + (x - t / s * w) ^ 2)⁻¹)))
    (Metric.ball_mem_nhds w hε)
    (Filter.Eventually.of_forall fun w' => (by fun_prop : Continuous fun x : ℝ => g (x * s) *
      ((x - t / s * w') * Real.exp (-(x - t / s * w') ^ 2 / 2))).aestronglyMeasurable)
    (by
      refine ((gI1.comp_sub_right (t / s * w)).norm.const_mul M).mono'
        (by fun_prop : Continuous fun x : ℝ => g (x * s) *
          ((x - t / s * w) * Real.exp (-(x - t / s * w) ^ 2 / 2))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
    (by fun_prop : Continuous fun x : ℝ => g (x * s) * (t / s *
      (((x - t / s * w) ^ 2 - 1) * Real.exp (-(x - t / s * w) ^ 2 / 2)))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x w' hw' => by
      have hd : |w' - w| < 1 / (|t / s| + 1) := by
        rw [← Real.dist_eq]
        exact hw'
      have hc : |t / s * w' - t / s * w| ≤ 1 := by
        rw [← mul_sub, abs_mul]
        have h3 : |t / s| * |w' - w| ≤ |t / s| * (1 / (|t / s| + 1)) :=
          mul_le_mul_of_nonneg_left hd.le (abs_nonneg _)
        have h4 : |t / s| * (1 / (|t / s| + 1)) ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]
          linarith
        linarith
      have hb1 := gauss_poly_bound (x - t / s * w')
      have hb2 := shift_bound x (t / s * w') (t / s * w) hc
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul (hM _) (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
        (by positivity) hM0
      linarith)
    (Integrable.const_mul (Integrable.const_mul
      ((integrable_inv_one_add_sq.comp_sub_right (t / s * w)).const_mul 24) (abs (t / s))) M)
    (Filter.Eventually.of_forall fun x w' _ => by
      have hu : HasDerivAt (fun w' : ℝ => x - t / s * w') (-(t / s)) w' := by
        simpa using ((hasDerivAt_id w').const_mul (t / s)).const_sub x
      have h5 := ((hψ (x - t / s * w')).comp w' hu).const_mul (g (x * s))
      exact h5.congr_deriv (by ring))
  refine key.2.congr_deriv ?_
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

/-- Scaling and shifting substitution on the line. -/
lemma sub_scale (G : ℝ → ℝ) (c s : ℝ) (hs : 0 < s) :
    ∫ x : ℝ, G (c + x * s) = s⁻¹ * ∫ y : ℝ, G y := by
  have h1 := Measure.integral_comp_mul_right (fun y => G (c + y)) s
  rw [h1, abs_of_pos (inv_pos.2 hs), smul_eq_mul, integral_add_left_eq_self]

lemma poly_gauss (z w : ℝ) :
    (1 + |z| * |w| + z ^ 2) * Real.exp (-z ^ 2 / 2) ≤ 8 * (1 + |w|) * (1 + z ^ 2)⁻¹ := by
  have hq := Real.quadratic_le_exp_of_nonneg (x := z ^ 2 / 2) (by positivity)
  have he : Real.exp (-z ^ 2 / 2) = (Real.exp (z ^ 2 / 2))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  have hpos : 0 < Real.exp (z ^ 2 / 2) := Real.exp_pos _
  rw [he, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hpos (by positivity)]
  have h1 : 1 + |z| * |w| + z ^ 2 ≤ (1 + |w|) * (1 + z ^ 2) := by
    have : |z| ≤ 1 + z ^ 2 := by nlinarith [sq_abs z, sq_nonneg (|z| - 1)]
    nlinarith [abs_nonneg w, mul_le_mul_of_nonneg_left this (abs_nonneg w)]
  have h2 : (1 + z ^ 2) ^ 2 ≤ 8 * Real.exp (z ^ 2 / 2) := by nlinarith [sq_nonneg z, sq_nonneg (z ^ 2)]
  have h3 : 0 ≤ 1 + |w| := by positivity
  calc (1 + |z| * |w| + z ^ 2) * (1 + z ^ 2) ≤ (1 + |w|) * (1 + z ^ 2) * (1 + z ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (1 + |w|) * (1 + z ^ 2) ^ 2 := by ring
    _ ≤ (1 + |w|) * (8 * Real.exp (z ^ 2 / 2)) := mul_le_mul_of_nonneg_left h2 h3
    _ = 8 * (1 + |w|) * Real.exp (z ^ 2 / 2) := by ring

/-- PROVED, lemma A2: derivative in `t` of the zeroth-moment integral. Method: substitute
`y = t w + x s` so that `t` sits only in the Gaussian kernel, differentiate under the integral
with a domination on a ball around `t`, and substitute back. -/
lemma dU_dt (g : ℝ → ℝ) (hg : Continuous g) (M : ℝ) (hM : ∀ x, |g x| ≤ M) (t w : ℝ)
    (ht : |t| < 1) :
    HasDerivAt (fun t : ℝ =>
        ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * ((fun _ => (1 : ℝ)) x * Real.exp (-x ^ 2 / 2)))
      (w / Real.sqrt (1 - t ^ 2) *
          (∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * (x * Real.exp (-x ^ 2 / 2))) -
        t / (1 - t ^ 2) *
          ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * ((x ^ 2 - 1) * Real.exp (-x ^ 2 / 2))) t := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  let Φ : ℝ → ℝ → ℝ := fun t y =>
    (Real.sqrt (1 - t ^ 2))⁻¹ * Real.exp (-(y - t * w) ^ 2 / (2 * (1 - t ^ 2)))
  let P : ℝ → ℝ → ℝ := fun t y =>
    t / (1 - t ^ 2) + (y - t * w) * w / (1 - t ^ 2) - t * (y - t * w) ^ 2 / (1 - t ^ 2) ^ 2
  have hσpos : ∀ t' : ℝ, |t'| < 1 → 0 < 1 - t' ^ 2 := by
    intro t' h
    have := abs_lt.1 h
    nlinarith
  -- back substitution
  have back : ∀ t' : ℝ, |t'| < 1 → ∀ H : ℝ → ℝ,
      ∫ y : ℝ, g y * (Φ t' y * H y) =
        ∫ x : ℝ, g (t' * w + x * Real.sqrt (1 - t' ^ 2)) *
          (Real.exp (-x ^ 2 / 2) * H (t' * w + x * Real.sqrt (1 - t' ^ 2))) := by
    intro t' h H
    have hσ := hσpos t' h
    have hs : 0 < Real.sqrt (1 - t' ^ 2) := Real.sqrt_pos.2 hσ
    have hs2 : Real.sqrt (1 - t' ^ 2) ^ 2 = 1 - t' ^ 2 := Real.sq_sqrt hσ.le
    have h1 := sub_scale (fun y => g y * (Φ t' y * H y)) (t' * w) _ hs
    calc ∫ y : ℝ, g y * (Φ t' y * H y)
        = Real.sqrt (1 - t' ^ 2) * (Real.sqrt (1 - t' ^ 2))⁻¹ * ∫ y : ℝ, g y * (Φ t' y * H y) := by
          rw [mul_inv_cancel₀ hs.ne', one_mul]
      _ = Real.sqrt (1 - t' ^ 2) * ∫ x : ℝ, g (t' * w + x * Real.sqrt (1 - t' ^ 2)) *
            (Φ t' (t' * w + x * Real.sqrt (1 - t' ^ 2)) *
              H (t' * w + x * Real.sqrt (1 - t' ^ 2))) := by rw [h1, mul_assoc]
      _ = _ := by
          rw [← integral_const_mul]
          congr 1
          funext x
          have hE : -(t' * w + x * Real.sqrt (1 - t' ^ 2) - t' * w) ^ 2 / (2 * (1 - t' ^ 2)) =
              -x ^ 2 / 2 := by
            have : (t' * w + x * Real.sqrt (1 - t' ^ 2) - t' * w) ^ 2 =
                x ^ 2 * Real.sqrt (1 - t' ^ 2) ^ 2 := by ring
            rw [this, hs2]
            field_simp
          simp only [Φ]
          rw [hE]
          field_simp
  -- radius of the ball around t
  set ρ : ℝ := (1 + |t|) / 2 with hρ
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have htρ : |t| < ρ := by rw [hρ]; linarith
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  set ε : ℝ := min (ρ - |t|) (1 / (|w| + 1)) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by positivity)
  set σ0 : ℝ := 1 - ρ ^ 2 with hσ0d
  have hσ0 : 0 < σ0 := by nlinarith
  have hball : ∀ t' ∈ Metric.ball t ε, |t'| ≤ ρ ∧ |t' * w - t * w| ≤ 1 := by
    intro t' ht'
    have hd : |t' - t| < ε := by rw [← Real.dist_eq]; exact ht'
    have hd1 : |t' - t| < ρ - |t| := lt_of_lt_of_le hd (min_le_left _ _)
    have hd2 : |t' - t| < 1 / (|w| + 1) := lt_of_lt_of_le hd (min_le_right _ _)
    refine ⟨?_, ?_⟩
    · have := abs_sub_abs_le_abs_sub t' t
      linarith
    · rw [← sub_mul, abs_mul]
      have h3 : |t' - t| * |w| ≤ 1 / (|w| + 1) * |w| :=
        mul_le_mul_of_nonneg_right hd2.le (abs_nonneg _)
      have h4 : 1 / (|w| + 1) * |w| ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one (by positivity)]; linarith
      linarith
  have hσρ : ∀ t' : ℝ, |t'| ≤ ρ → σ0 ≤ 1 - t' ^ 2 ∧ 1 - t' ^ 2 ≤ 1 := by
    intro t' h
    have h1 : t' ^ 2 ≤ ρ ^ 2 := by
      rw [← sq_abs t']; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    exact ⟨by linarith, by nlinarith [sq_nonneg t']⟩
  have hlt : ∀ t' : ℝ, |t'| ≤ ρ → |t'| < 1 := fun t' h => lt_of_le_of_lt h hρ1
  -- bounds on the kernel and on its logarithmic derivative
  have hΦb : ∀ t' : ℝ, |t'| ≤ ρ → ∀ y : ℝ,
      |Φ t' y| ≤ σ0⁻¹ * Real.exp (-(y - t' * w) ^ 2 / 2) := by
    intro t' h y
    obtain ⟨h1, h2⟩ := hσρ t' h
    have hσ : 0 < 1 - t' ^ 2 := hσ0.trans_le h1
    have hs : σ0 ≤ Real.sqrt (1 - t' ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    simp only [Φ]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 hσ))]
    apply mul_le_mul (inv_anti₀ hσ0 hs) _ (Real.exp_pos _).le (inv_pos.2 hσ0).le
    apply Real.exp_le_exp.2
    have : (y - t' * w) ^ 2 / 2 ≤ (y - t' * w) ^ 2 / (2 * (1 - t' ^ 2)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    rw [neg_div, neg_div]; linarith
  have hPb : ∀ t' : ℝ, |t'| ≤ ρ → ∀ y : ℝ,
      |P t' y| ≤ σ0⁻¹ ^ 2 * (1 + |y - t' * w| * |w| + (y - t' * w) ^ 2) := by
    intro t' h y
    obtain ⟨h1, h2⟩ := hσρ t' h
    have hσ : 0 < 1 - t' ^ 2 := hσ0.trans_le h1
    have ht1 : |t'| ≤ 1 := (hlt t' h).le
    have hP : P t' y = (t' * (1 - t' ^ 2) + (y - t' * w) * w * (1 - t' ^ 2) -
        t' * (y - t' * w) ^ 2) / (1 - t' ^ 2) ^ 2 := by
      simp only [P]; field_simp
    rw [hP]
    generalize 1 - t' ^ 2 = σ at hσ h1 h2 ⊢
    generalize y - t' * w = z
    rw [abs_div, abs_of_pos (by positivity : 0 < σ ^ 2)]
    have e1 : |t' * σ| ≤ 1 := by
      rw [abs_mul, abs_of_pos hσ]; nlinarith [abs_nonneg t']
    have e2 : |z * w * σ| ≤ |z| * |w| := by
      rw [abs_mul, abs_mul, abs_of_pos hσ]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h2
    have e3 : |t' * z ^ 2| ≤ z ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg z)]
      exact mul_le_of_le_one_left (sq_nonneg z) ht1
    have hnum : |t' * σ + z * w * σ - t' * z ^ 2| ≤ 1 + |z| * |w| + z ^ 2 := by
      calc |t' * σ + z * w * σ - t' * z ^ 2| ≤ |t' * σ + z * w * σ| + |t' * z ^ 2| :=
            abs_sub _ _
        _ ≤ |t' * σ| + |z * w * σ| + |t' * z ^ 2| := by
            have := abs_add_le (t' * σ) (z * w * σ); linarith
        _ ≤ _ := by linarith
    rw [div_eq_mul_inv, mul_comm]
    apply mul_le_mul _ hnum (abs_nonneg _) (by positivity)
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.2 hσ.le) (inv_anti₀ hσ0 h1) 2
  -- derivative of the kernel in t
  have hΦd : ∀ t' : ℝ, |t'| < 1 → ∀ y : ℝ, HasDerivAt (fun t => Φ t y) (Φ t' y * P t' y) t' := by
    intro t' h y
    have hσ := hσpos t' h
    have hd1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * t')) t' := by
      simpa using ((hasDerivAt_pow 2 t').const_sub 1)
    have hd2 := (hd1.sqrt hσ.ne').inv (Real.sqrt_pos.2 hσ).ne'
    have hn : HasDerivAt (fun t : ℝ => -(y - t * w) ^ 2) (2 * (y - t' * w) * w) t' := by
      have h0 : HasDerivAt (fun t : ℝ => y - t * w) (-w) t' := by
        simpa using ((hasDerivAt_id' t').mul_const w).const_sub y
      have h1 := (h0.pow 2).neg
      exact h1.congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    have hdd : HasDerivAt (fun t : ℝ => 2 * (1 - t ^ 2)) (2 * (-(2 * t'))) t' := hd1.const_mul 2
    have hd3 := hn.div hdd (by positivity)
    have hd4 := (Real.hasDerivAt_exp _).comp t' hd3
    have hd5 := hd2.mul hd4
    refine hd5.congr_deriv ?_
    simp only [Φ, P, Function.comp, Pi.inv_apply, Pi.div_apply]
    have hs : 0 < Real.sqrt (1 - t' ^ 2) := Real.sqrt_pos.2 hσ
    have hs2 : Real.sqrt (1 - t' ^ 2) ^ 2 = 1 - t' ^ 2 := Real.sq_sqrt hσ.le
    generalize Real.sqrt (1 - t' ^ 2) = s at hs hs2 ⊢
    rw [← hs2]
    field_simp
    ring
  have hΦc : ∀ t' : ℝ, Continuous (Φ t') := fun t' => by simp only [Φ]; fun_prop
  have hPc : ∀ t' : ℝ, Continuous (P t') := fun t' => by simp only [P]; fun_prop
  -- representation of the left side as an integral against the kernel
  have hrep : ∀ t' : ℝ, |t'| < 1 →
      ∫ x : ℝ, g (t' * w + x * Real.sqrt (1 - t' ^ 2)) *
          ((fun _ => (1 : ℝ)) x * Real.exp (-x ^ 2 / 2)) =
        ∫ y : ℝ, g y * (Φ t' y * 1) := by
    intro t' h
    rw [back t' h (fun _ => 1)]
    congr 1
    funext x
    ring
  -- domination
  set D : ℝ := σ0⁻¹ ^ 3 * (8 * (1 + |w|)) with hD
  have hbnd : ∀ t' : ℝ, |t'| ≤ ρ → |t' * w - t * w| ≤ 1 → ∀ y : ℝ,
      ‖g y * (Φ t' y * P t' y)‖ ≤ M * (D * (3 * (1 + (y - t * w) ^ 2)⁻¹)) := by
    intro t' h1 h2 y
    have a1 := hΦb t' h1 y
    have a2 := hPb t' h1 y
    have a3 := poly_gauss (y - t' * w) w
    have a4 := shift_bound y (t' * w) (t * w) h2
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul (hM y) ?_ (by positivity) hM0
    calc |Φ t' y| * |P t' y| ≤ (σ0⁻¹ * Real.exp (-(y - t' * w) ^ 2 / 2)) *
          (σ0⁻¹ ^ 2 * (1 + |y - t' * w| * |w| + (y - t' * w) ^ 2)) :=
          mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
      _ = σ0⁻¹ ^ 3 * ((1 + |y - t' * w| * |w| + (y - t' * w) ^ 2) *
            Real.exp (-(y - t' * w) ^ 2 / 2)) := by ring
      _ ≤ σ0⁻¹ ^ 3 * (8 * (1 + |w|) * (1 + (y - t' * w) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left a3 (by positivity)
      _ ≤ σ0⁻¹ ^ 3 * (8 * (1 + |w|) * (3 * (1 + (y - t * w) ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a4 (by positivity)) (by positivity)
      _ = D * (3 * (1 + (y - t * w) ^ 2)⁻¹) := by rw [hD]; ring
  have hFi : Integrable (fun y => g y * (Φ t y * 1)) := by
    refine ((((integrable_inv_one_add_sq.comp_sub_right (t * w)).const_mul
      (8 * (1 + |w|))).const_mul σ0⁻¹).const_mul M).mono'
      (hg.mul ((hΦc t).mul continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    have a1 := hΦb t htρ.le y
    have a3 := poly_gauss (y - t * w) w
    have a5 : Real.exp (-(y - t * w) ^ 2 / 2) ≤
        (1 + |y - t * w| * |w| + (y - t * w) ^ 2) * Real.exp (-(y - t * w) ^ 2 / 2) :=
      le_mul_of_one_le_left (Real.exp_pos _).le
        (by nlinarith [mul_nonneg (abs_nonneg (y - t * w)) (abs_nonneg w), sq_nonneg (y - t * w)])
    rw [mul_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul (hM y) ?_ (abs_nonneg _) hM0
    calc |Φ t y| ≤ σ0⁻¹ * Real.exp (-(y - t * w) ^ 2 / 2) := a1
      _ ≤ σ0⁻¹ * (8 * (1 + |w|) * (1 + (y - t * w) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (a5.trans a3) (by positivity)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t' y => g y * (Φ t' y * 1)) (F' := fun t' y => g y * (Φ t' y * P t' y))
    (x₀ := t) (bound := fun y => M * (D * (3 * (1 + (y - t * w) ^ 2)⁻¹)))
    (Metric.ball_mem_nhds t hε0)
    (Filter.Eventually.of_forall fun t' =>
      (hg.mul ((hΦc t').mul continuous_const)).aestronglyMeasurable)
    hFi
    ((hg.mul ((hΦc t).mul (hPc t))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y t' ht' => hbnd t' (hball t' ht').1 (hball t' ht').2 y)
    ((((integrable_inv_one_add_sq.comp_sub_right (t * w)).const_mul 3).const_mul D).const_mul M)
    (Filter.Eventually.of_forall fun y t' ht' => by
      have := ((hΦd t' (hlt t' (hball t' ht').1) y).mul_const 1).const_mul (g y)
      exact this.congr_deriv (by ring))
  have hev : (fun t' : ℝ => ∫ x : ℝ, g (t' * w + x * Real.sqrt (1 - t' ^ 2)) *
      ((fun _ => (1 : ℝ)) x * Real.exp (-x ^ 2 / 2))) =ᶠ[nhds t]
      fun t' => ∫ y : ℝ, g y * (Φ t' y * 1) :=
    Filter.eventually_of_mem (IsOpen.mem_nhds (isOpen_lt continuous_abs continuous_const) ht)
      (fun t' h => hrep t' h)
  refine (key.2.congr_of_eventuallyEq hev).congr_deriv ?_
  show ∫ y : ℝ, g y * (Φ t y * P t y) = _
  rw [back t ht (P t)]
  have hσ := hσpos t ht
  have hs : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.2 hσ
  have hs2 : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hσ.le
  have hI : ∀ q : ℝ → ℝ, Continuous q → Integrable (fun x : ℝ => q x * Real.exp (-x ^ 2 / 2)) →
      Integrable (fun x : ℝ => g (t * w + x * Real.sqrt (1 - t ^ 2)) *
        (q x * Real.exp (-x ^ 2 / 2))) := by
    intro q hq hqi
    refine (hqi.norm.const_mul M).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  have hfun : (fun x : ℝ => g (t * w + x * Real.sqrt (1 - t ^ 2)) *
      (Real.exp (-x ^ 2 / 2) * P t (t * w + x * Real.sqrt (1 - t ^ 2)))) =
      fun x => w / Real.sqrt (1 - t ^ 2) *
          (g (t * w + x * Real.sqrt (1 - t ^ 2)) * (x * Real.exp (-x ^ 2 / 2))) -
        t / (1 - t ^ 2) *
          (g (t * w + x * Real.sqrt (1 - t ^ 2)) * ((x ^ 2 - 1) * Real.exp (-x ^ 2 / 2))) := by
    funext x
    simp only [P]
    generalize g (t * w + x * Real.sqrt (1 - t ^ 2)) = G
    generalize Real.sqrt (1 - t ^ 2) = s at hs hs2 ⊢
    rw [← hs2]
    field_simp
    ring
  rw [hfun, integral_sub ((hI (fun x => x) continuous_id gI1).const_mul _)
    ((hI (fun x => x ^ 2 - 1) (by fun_prop) gI2).const_mul _), integral_const_mul,
    integral_const_mul]

/-- PROVED from `dK1_dw` and `dU_dt`: the Stein equation on a cut, in normalised notation. -/
lemma kernel_ode_aux (g : ℝ → ℝ) (hg : Continuous g) (M : ℝ) (hM : ∀ x, |g x| ≤ M)
    (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) (w : ℝ) :
    HasDerivAt (fun w : ℝ => ∫ t in a..b, t ^ (m + 1) / Real.sqrt (1 - t ^ 2) *
          ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * (x * Real.exp (-x ^ 2 / 2)))
        (w * (∫ t in a..b, t ^ (m + 1) / Real.sqrt (1 - t ^ 2) *
          ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * (x * Real.exp (-x ^ 2 / 2))) +
        (((m + 1 : ℕ) : ℝ) * (∫ t in a..b, t ^ m *
          ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) *
            ((fun _ => (1 : ℝ)) x * Real.exp (-x ^ 2 / 2))) -
        b ^ (m + 1) * (∫ x : ℝ, g (b * w + x * Real.sqrt (1 - b ^ 2)) *
            ((fun _ => (1 : ℝ)) x * Real.exp (-x ^ 2 / 2))) +
        a ^ (m + 1) * (∫ x : ℝ, g (a * w + x * Real.sqrt (1 - a ^ 2)) *
            ((fun _ => (1 : ℝ)) x * Real.exp (-x ^ 2 / 2))))) w := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hb0 : 0 ≤ b := ha.trans hab
  have hσ : 0 < 1 - b ^ 2 := by nlinarith
  have hI0' : Integrable (fun x : ℝ => (fun _ => (1 : ℝ)) x * Real.exp (-x ^ 2 / 2)) := by
    simpa using gI0
  have hI1' : Integrable (fun x : ℝ => (fun y : ℝ => y) x * Real.exp (-x ^ 2 / 2)) := gI1
  have hI2' : Integrable (fun x : ℝ => (fun y : ℝ => y ^ 2 - 1) x * Real.exp (-x ^ 2 / 2)) := gI2
  have hc0 : ∀ w : ℝ, Continuous (fun t : ℝ => ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) *
      ((fun _ => (1 : ℝ)) x * Real.exp (-x ^ 2 / 2))) :=
    fun w => Kq_cont g hg M hM (fun _ => 1) (by fun_prop) hI0' w
  have hc1 : ∀ w : ℝ, Continuous (fun t : ℝ => ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) *
      (x * Real.exp (-x ^ 2 / 2))) :=
    fun w => Kq_cont g hg M hM (fun y => y) (by fun_prop) hI1' w
  have hc2 : ∀ w : ℝ, Continuous (fun t : ℝ => ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) *
      ((x ^ 2 - 1) * Real.exp (-x ^ 2 / 2))) :=
    fun w => Kq_cont g hg M hM (fun y => y ^ 2 - 1) (by fun_prop) hI2' w
  have hpre1 : Measurable (fun t : ℝ => t ^ (m + 1) / Real.sqrt (1 - t ^ 2)) := by fun_prop
  have hpre2 : Measurable (fun t : ℝ => t / Real.sqrt (1 - t ^ 2)) := by fun_prop
  have htI : ∀ t ∈ Set.uIcc a b, 0 ≤ t ∧ t ≤ b := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact ⟨ha.trans ht.1, ht.2⟩
  have hsq : ∀ t : ℝ, 0 ≤ t → t ≤ b → 1 - b ^ 2 ≤ 1 - t ^ 2 := by
    intro t h0 h1
    nlinarith
  have hFint : IntervalIntegrable (fun t : ℝ => t ^ (m + 1) / Real.sqrt (1 - t ^ 2) *
      ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * (x * Real.exp (-x ^ 2 / 2))) volume a b := by
    have h1 := integrable_t g hg M hM (m + 1) w a ⟨ha, hab.trans hb.le⟩
    have h2 := h1.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc_of_le hab hb.le))
    refine IntervalIntegrable.congr (fun t _ => ?_) h2
    show _ * (∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * x * Real.exp (-x ^ 2 / 2)) = _
    congr 2
    funext x
    ring
  have key1 := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (w : ℝ) (t : ℝ) => t ^ (m + 1) / Real.sqrt (1 - t ^ 2) *
      ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * (x * Real.exp (-x ^ 2 / 2)))
    (F' := fun (w : ℝ) (t : ℝ) => t ^ (m + 1) / Real.sqrt (1 - t ^ 2) *
      (t / Real.sqrt (1 - t ^ 2) *
        ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * ((x ^ 2 - 1) * Real.exp (-x ^ 2 / 2))))
    (x₀ := w) (a := a) (b := b) (s := Set.univ)
    (bound := fun _ => 1 / (1 - b ^ 2) *
      (M * ∫ x : ℝ, ‖(fun y : ℝ => y ^ 2 - 1) x * Real.exp (-x ^ 2 / 2)‖))
    Filter.univ_mem
    (Filter.Eventually.of_forall fun w' =>
      (hpre1.mul (hc1 w').measurable).aestronglyMeasurable)
    hFint
    (hpre1.mul (hpre2.mul (hc2 w).measurable)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ht w' _ => by
      rw [Set.uIoc_of_le hab] at ht
      have ht0 : 0 ≤ t := ha.trans ht.1.le
      have h1t : 1 - b ^ 2 ≤ 1 - t ^ 2 := hsq t ht0 ht.2
      have hspos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.2 (by linarith)
      have hs2 : Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) = 1 - t ^ 2 :=
        Real.mul_self_sqrt (by linarith)
      have hK := Kq_bound g M hM (fun y : ℝ => y ^ 2 - 1) hI2' (t * w') (Real.sqrt (1 - t ^ 2))
      have hpre : t ^ (m + 1) / Real.sqrt (1 - t ^ 2) * (t / Real.sqrt (1 - t ^ 2)) ≤
          1 / (1 - b ^ 2) := by
        rw [div_mul_div_comm, hs2]
        refine div_le_div₀ zero_le_one ?_ hσ h1t
        have h2 : t ^ (m + 1) ≤ 1 := pow_le_one₀ ht0 (ht.2.trans hb.le)
        nlinarith [pow_nonneg ht0 (m + 1)]
      have hnn : 0 ≤ t ^ (m + 1) / Real.sqrt (1 - t ^ 2) * (t / Real.sqrt (1 - t ^ 2)) := by
        positivity
      rw [← mul_assoc, norm_mul, Real.norm_eq_abs, abs_of_nonneg hnn]
      exact mul_le_mul hpre hK (norm_nonneg _) (by positivity))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht w' _ => by
      rw [Set.uIoc_of_le hab] at ht
      have ht0 : 0 ≤ t := ha.trans ht.1.le
      have htabs : |t| < 1 := by rw [abs_of_nonneg ht0]; exact lt_of_le_of_lt ht.2 hb
      exact (dK1_dw g hg M hM t w' htabs).const_mul _)
  obtain ⟨hF'int, hder⟩ := key1
  have hUint : IntervalIntegrable (fun t : ℝ => ((m + 1 : ℕ) : ℝ) * (t ^ m *
      ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) *
        ((fun _ => (1 : ℝ)) x * Real.exp (-x ^ 2 / 2)))) volume a b :=
    (Continuous.intervalIntegrable (by
      have := hc0 w
      fun_prop) _ _)
  have hφ : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => t ^ (m + 1) *
      ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * ((fun _ => (1 : ℝ)) x * Real.exp (-x ^ 2 / 2)))
      (((m + 1 : ℕ) : ℝ) * (t ^ m *
        ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) *
          ((fun _ => (1 : ℝ)) x * Real.exp (-x ^ 2 / 2))) +
        w * (t ^ (m + 1) / Real.sqrt (1 - t ^ 2) *
          ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * (x * Real.exp (-x ^ 2 / 2))) -
        t ^ (m + 1) / Real.sqrt (1 - t ^ 2) * (t / Real.sqrt (1 - t ^ 2) *
          ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * ((x ^ 2 - 1) * Real.exp (-x ^ 2 / 2)))) t := by
    intro t ht
    obtain ⟨ht0, htb⟩ := htI t ht
    have htabs : |t| < 1 := by rw [abs_of_nonneg ht0]; exact lt_of_le_of_lt htb hb
    have h1t : 1 - b ^ 2 ≤ 1 - t ^ 2 := hsq t ht0 htb
    have hspos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.2 (by linarith)
    have hs2 : Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) = 1 - t ^ 2 :=
      Real.mul_self_sqrt (by linarith)
    have h := (hasDerivAt_pow (m + 1) t).mul (dU_dt g hg M hM t w htabs)
    refine h.congr_deriv ?_
    have h3 : t / (1 - t ^ 2) = 1 / Real.sqrt (1 - t ^ 2) * (t / Real.sqrt (1 - t ^ 2)) := by
      rw [div_mul_div_comm, one_mul, hs2]
    rw [h3]
    simp only [Nat.add_sub_cancel]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ
    ((hUint.add (hFint.const_mul w)).sub hF'int)
  rw [intervalIntegral.integral_sub (hUint.add (hFint.const_mul w)) hF'int,
    intervalIntegral.integral_add hUint (hFint.const_mul w),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  refine hder.congr_deriv ?_
  linarith

/-- PROVED from `kernel_ode_aux` (Stein route; see progress.txt): on a
cut `[a, b]` with `b < 1` the `t`-integral, as a function of `w`, solves `h' = w h + r` with the
explicit `r` bounded in `r_bound`. -/
lemma kernel_ode_explicit (g : ℝ → ℝ) (hg : Continuous g) (M : ℝ) (hM : ∀ x, |g x| ≤ M)
    (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) (w : ℝ) :
    HasDerivAt (fun w : ℝ => ∫ t in a..b, t ^ (m + 1) / Real.sqrt (1 - t ^ 2) *
          ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * x * Real.exp (-x ^ 2 / 2))
        (w * (∫ t in a..b, t ^ (m + 1) / Real.sqrt (1 - t ^ 2) *
          ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * x * Real.exp (-x ^ 2 / 2)) +
        (((m + 1 : ℕ) : ℝ) * (∫ t in a..b, t ^ m *
          ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2)) -
        b ^ (m + 1) * (∫ x : ℝ, g (b * w + x * Real.sqrt (1 - b ^ 2)) * Real.exp (-x ^ 2 / 2)) +
        a ^ (m + 1) * (∫ x : ℝ, g (a * w + x * Real.sqrt (1 - a ^ 2)) * Real.exp (-x ^ 2 / 2))))
        w := by
  have e1 : ∀ t w : ℝ, ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * x * Real.exp (-x ^ 2 / 2) =
      ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * (x * Real.exp (-x ^ 2 / 2)) := by
    intro t w
    congr 1
    funext x
    ring
  have e0 : ∀ t w : ℝ, ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2) =
      ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) *
        ((fun _ => (1 : ℝ)) x * Real.exp (-x ^ 2 / 2)) := by
    intro t w
    congr 1
    funext x
    simp
  simp only [e1, e0]
  exact kernel_ode_aux g hg M hM m a b ha hab hb w

/-- PROVED from `kernel_ode_explicit` and `r_bound`. -/
lemma kernel_ode (g : ℝ → ℝ) (hg : Continuous g) (M : ℝ) (hM : ∀ x, |g x| ≤ M)
    (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    ∃ r : ℝ → ℝ, (∀ w, |r w| ≤ 2 * Real.sqrt (2 * Real.pi) * M) ∧
      ∀ w : ℝ, HasDerivAt (fun w : ℝ => ∫ t in a..b, t ^ n / Real.sqrt (1 - t ^ 2) *
          ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * x * Real.exp (-x ^ 2 / 2))
        (w * (∫ t in a..b, t ^ n / Real.sqrt (1 - t ^ 2) *
          ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * x * Real.exp (-x ^ 2 / 2)) + r w) w := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ⟨_, fun w => r_bound g M hM m a b ha hab hb.le w,
    fun w => kernel_ode_explicit g hg M hM m a b ha hab hb w⟩

/-- PROVED from `kernel_ode`, `integrable_t` and `stein_bound`: the bound, uniform in the cut. -/
lemma dual_bound (g : ℝ → ℝ) (hg : Continuous g) (M : ℝ) (hM : ∀ x, |g x| ≤ M)
    (n : ℕ) (hn : 1 ≤ n) (w a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    |dualForm g n w a| ≤ 8 * Real.sqrt Real.pi * M := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hconst : 2 * Real.sqrt (2 * Real.pi) * M ≤ 8 * Real.sqrt Real.pi * M := by
    have h1 : Real.sqrt (2 * Real.pi) ≤ 4 * Real.sqrt Real.pi := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
      nlinarith [Real.pi_pos]
    nlinarith
  have key : ∀ b : ℝ, a ≤ b → b < 1 →
      |w * ∫ t in a..b, t ^ n / Real.sqrt (1 - t ^ 2) *
        ∫ x : ℝ, g (t * w + x * Real.sqrt (1 - t ^ 2)) * x * Real.exp (-x ^ 2 / 2)| ≤
        2 * Real.sqrt (2 * Real.pi) * M := by
    intro b hab hb
    obtain ⟨r, hr, hd⟩ := kernel_ode g hg M hM n hn a b ha.1 hab hb
    exact stein_bound _ r _ (2 * M * (Real.pi / 2)) hd hr
      (fun w' => int_bound g M hM n w' a b ha.1 hab hb.le) w
  unfold dualForm
  rcases eq_or_lt_of_le ha.2 with h1 | h1
  · rw [h1, intervalIntegral.integral_same, mul_zero, abs_zero]
    positivity
  · have hcont := intervalIntegral.continuousOn_primitive_interval'
      (integrable_t g hg M hM n w a ha) Set.left_mem_uIcc
    have hsub : Set.Ioo a 1 ⊆ Set.uIcc a 1 := by
      rw [Set.uIcc_of_le ha.2]
      exact Set.Ioo_subset_Icc_self
    have hcw := (hcont 1 Set.right_mem_uIcc).mono_of_mem_nhdsWithin (s := Set.Iio 1)
      (Filter.mem_of_superset (Ioo_mem_nhdsLT h1) hsub)
    have ht := (hcw.tendsto.const_mul w).abs
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT h1] with b hb
    exact (key b hb.1.le hb.2).trans hconst

end OMA.P_mo_146805

theorem OMA.solution : type_of% @OMA.S_mo_146805.main := by
  intro g hg M hM n hn w
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  rcases OMA.P_mo_146805.reduction g hg M hM n w with h | ⟨a, ha, h⟩
  · rw [h, abs_zero]
    positivity
  · rw [h]
    exact OMA.P_mo_146805.dual_bound g hg.continuous M hM n hn w a ha
