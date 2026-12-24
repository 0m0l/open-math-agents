import OMAReductions.R_PowerfulNumbersDensity_error_term_improvement_R1_H1_R1

-- Step PowerfulNumbersDensity.error_term_improvement.R1.H1.R1.H2: hypothesis H2 of reduction PowerfulNumbersDensity.error_term_improvement.R1.H1.R1
-- Credit: @apullin

/-! Analytic and finite-sum lemmas for the first smoothed Möbius mean. -/

namespace PowerfulMertens

open Complex Set MeasureTheory Filter Asymptotics Metric
open scoped Topology ArithmeticFunction.Moebius

noncomputable section

-- A bounded fractional-part integrand extends the zeta formula to the right half-plane.
def fractTail : ℝ → ℂ := (Ioi (1 : ℝ)).indicator fun u => ((Int.fract u : ℝ) : ℂ)

lemma fractTail_bound (u : ℝ) : ‖fractTail u‖ ≤ 1 := by
  by_cases hu : 1 < u
  · simpa [fractTail, hu, abs_of_nonneg (Int.fract_nonneg u)] using (Int.fract_lt_one u).le
  · simp [fractTail, hu]

lemma fractTail_meas : Measurable fractTail :=
  (continuous_ofReal.measurable.comp measurable_fract).indicator measurableSet_Ioi

def fractAux (s : ℂ) : ℂ := mellin fractTail (-s)

lemma fractAux_eq (s : ℂ) :
    fractAux s = ∫ u : ℝ in Ioi 1, (u : ℂ) ^ (-s - 1) * ((Int.fract u : ℝ) : ℂ) := by
  unfold fractAux mellin fractTail
  simp_rw [← indicator_smul]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset]
  · simp only [smul_eq_mul]
  · intro u hu
    exact mem_Ioi.mpr (zero_lt_one.trans (mem_Ioi.mp hu))

lemma fractAux_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ fractAux s := by
  have hlo : LocallyIntegrableOn fractTail (Ioi (0 : ℝ)) :=
    (locallyIntegrableOn_const (1 : ℝ)).mono fractTail_meas.aestronglyMeasurable <|
      Eventually.of_forall fun u => by simpa using fractTail_bound u
  have htop : fractTail =O[atTop] (fun u => u ^ (-(0 : ℝ))) :=
    isBigO_of_le atTop fun u => by simpa using fractTail_bound u
  have hbot : fractTail =O[𝓝[>] 0] (fun u => u ^ (-(-s.re - 1))) := by
    apply IsBigO.of_bound 0
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with u hu
    simp [fractTail, not_lt_of_ge (le_of_lt (mem_Iio.mp hu))]
  exact (mellin_differentiableAt_of_isBigO_rpow hlo htop (by simpa using neg_neg_of_pos hs)
    hbot (by simp)).comp s (differentiableAt_id.neg)

lemma fractAux_int {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-s - 1) * ((Int.fract u : ℝ) : ℂ)) (Ioi 1) := by
  have hp : (-s - 1).re < -1 := by simp; linarith
  refine Integrable.mono (integrableOn_Ioi_cpow_of_lt hp zero_lt_one) ?_ ?_
  · exact ((continuous_ofReal.measurable.pow_const _).mul
      (continuous_ofReal.measurable.comp measurable_fract)).aestronglyMeasurable
  · exact Eventually.of_forall fun u => by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg u)]
      exact mul_le_of_le_one_right (norm_nonneg _) (Int.fract_lt_one u).le

lemma fractAux_bound {s : ℂ} (hs : 0 < s.re) : ‖fractAux s‖ ≤ 1 / s.re := by
  have hI : IntegrableOn (fun u : ℝ => u ^ (-s.re - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  rw [fractAux_eq]
  calc
    _ ≤ ∫ u : ℝ in Ioi 1, u ^ (-s.re - 1) := by
      apply norm_integral_le_of_norm_le hI
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      simp only [norm_mul, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hu), sub_re,
        neg_re, one_re, norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg u)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (zero_lt_one.trans hu).le _)
        (Int.fract_lt_one u).le
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, show -s.re - 1 + 1 = -s.re by ring]
      simp

lemma zeta_above_one_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ((s - 1)⁻¹ - fractAux s) := by
  have hO : (fun n : ℕ => ∑ _k ∈ Finset.Icc 1 n, (1 : ℂ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := isBigO_of_le atTop (fun n => by simp [Nat.card_Icc])
  have hL := LSeries_eq_mul_integral (1 : ℕ → ℂ) zero_le_one hs
    (LSeriesSummable_one_iff.mpr hs) hO
  rw [LSeries_one_eq_riemannZeta hs] at hL
  simp only [Pi.one_apply, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    mul_one, show -(s + 1) = -s - 1 by ring] at hL
  rw [hL, fractAux_eq]
  congr 1
  have hpow : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs) zero_lt_one
  have hfr := fractAux_int (zero_lt_one.trans hs)
  calc
    _ = ∫ u : ℝ in Ioi 1, ((u : ℂ) ^ (-s) -
        (u : ℂ) ^ (-s - 1) * ((Int.fract u : ℝ) : ℂ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have hu0 : 0 < u := zero_lt_one.trans hu
      have he : ((u : ℂ) ^ (-s - 1)) * (u : ℂ) = (u : ℂ) ^ (-s) := by
        conv_lhs => arg 2; rw [← cpow_one (u : ℂ)]
        rw [← cpow_add _ _ (ofReal_ne_zero.mpr hu0.ne'), sub_add_cancel]
      dsimp only
      rw [← he, ← mul_sub, mul_comm]
      congr 1
      rw [Int.fract, ofReal_sub, sub_sub_cancel, ofReal_intCast]
      exact_mod_cast (Int.natCast_floor_eq_floor hu0.le)
    _ = _ := by
      rw [integral_sub hpow hfr, integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs)
        zero_lt_one, ofReal_one, one_cpow, show -s + 1 = -(s - 1) by ring]
      simp only [div_neg, neg_div, neg_neg, one_div]

/-- The pole-removed zeta function, divided by s to obtain linear growth. -/
def zetaG (s : ℂ) : ℂ := riemannZeta₁ s / s

lemma zetaG_eq {s : ℂ} (hs : 0 < s.re) : zetaG s = 1 - (s - 1) * fractAux s := by
  let U : Set ℂ := {z | 0 < z.re}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUc : Convex ℝ U := (convex_Ioi (0 : ℝ)).linear_preimage reCLM.toLinearMap
  have hdg : DifferentiableOn ℂ zetaG U := by
    intro z hz
    have hn : z ≠ 0 := by
      intro he
      simp [U, he] at hz
    exact (differentiable_riemannZeta₁.differentiableAt.div differentiableAt_id hn).differentiableWithinAt
  have hdf : DifferentiableOn ℂ (fun z => 1 - (z - 1) * fractAux z) U := by
    intro z hz
    have h := fractAux_diff hz
    exact (show DifferentiableAt ℂ (fun z => 1 - (z - 1) * fractAux z) z by fun_prop).differentiableWithinAt
  refine (hdg.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
    (hdf.analyticOnNhd hUo) hUc.isPreconnected (z₀ := 2) (by norm_num [U]) ?_ hs
  filter_upwards [(isOpen_lt (f := fun _ : ℂ => (1 : ℝ)) continuous_const continuous_re).mem_nhds
    (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with z hz
  change 1 < z.re at hz
  have h0 : z ≠ 0 := by intro e; norm_num [e] at hz
  have h1 : z - 1 ≠ 0 := by
    intro e
    have e' := congrArg Complex.re (sub_eq_zero.mp e)
    simp at e'
    linarith
  have h := riemannZeta_eq_inv_sub_mul (sub_ne_zero.mp h1)
  rw [zeta_above_one_integral hz] at h
  unfold zetaG
  apply (div_eq_iff h0).mpr
  apply (mul_left_cancel₀ (inv_ne_zero h1 : (z - 1)⁻¹ ≠ 0))
  rw [← h]
  field_simp


-- Integrate the logarithmic derivative to avoid a branch cut on the disc.
lemma normalizedLog {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ g (ball 0 R)) (hn : ∀ z ∈ ball 0 R, g z ≠ 0) :
    ∃ p : ℂ → ℂ, DifferentiableOn ℂ p (ball 0 R) ∧ p 0 = 0 ∧
      ∀ z ∈ ball 0 R, exp (p z) * g 0 = g z := by
  have U0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hv := (hd.deriv isOpen_ball).fun_div hd hn
  obtain ⟨p, hp, hpd⟩ := hv.isExactOn_ball.with_val_at 0 (0 : ℂ)
  have hD (z) (hz : z ∈ ball 0 R) : HasDerivAt p (deriv g z / g z) z := hpd z hz
  have hq (z) (hz : z ∈ ball 0 R) :
      HasDerivAt (fun w => exp (-p w) * g w) 0 z := by
    have d := ((hasDerivAt_exp (-p z)).comp z (hD z hz).neg).mul
      (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have he : exp (-p z) * -(deriv g z / g z) * g z +
        exp (-p z) * deriv g z = 0 := by
      field_simp [hn z hz]
      ring
    exact he ▸ d
  have eq := isOpen_ball.eqOn_of_deriv_eq (convex_ball (0 : ℂ) R).isPreconnected
    (fun z hz => (hq z hz).differentiableAt.differentiableWithinAt)
    (differentiableOn_const (g 0)) (fun z hz => by rw [(hq z hz).deriv, deriv_const]) U0
    (show exp (-p 0) * g 0 = g 0 by simp [hp])
  refine ⟨p, fun z hz => (hD z hz).differentiableAt.differentiableWithinAt, hp, fun z hz => ?_⟩
  have h := eq hz
  change exp (-p z) * g z = g 0 at h
  rw [← h, ← mul_assoc, ← exp_add]
  simp

lemma inverse_small_ball {g : ℂ → ℂ} {R A D : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ g (ball 0 R)) (hn : ∀ z ∈ ball 0 R, g z ≠ 0)
    (hA : 1 ≤ A) (hD : 1 ≤ D) (hbound : ∀ z ∈ ball 0 R, ‖g z‖ ≤ A)
    (hcenter : ‖(g 0)⁻¹‖ ≤ D) {w : ℂ} (hw : ‖w‖ ≤ R / 5) :
    ‖(g w)⁻¹‖ ≤ D * (2 * A * D) ^ (1 / 2 : ℝ) := by
  obtain ⟨p, hpd, hp0, hpg⟩ := normalizedLog hR hd hn
  have h0 := hn 0 (mem_ball_self hR)
  have hw' : w ∈ ball 0 R := mem_ball_zero_iff.mpr (by linarith)
  have hpw (z) (hz : z ∈ ball 0 R) : exp (p z) = g z * (g 0)⁻¹ := by
    rw [← hpg z hz, mul_assoc, mul_inv_cancel₀ h0, mul_one]
  let M := Real.log (2 * A * D)
  have hA0 : 0 < A := by linarith
  have hD0 : 0 < D := by linarith
  have hP : 1 < 2 * A * D := by nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hD)]
  have hM : 0 < M := Real.log_pos hP
  have hM' (z) (hz : z ∈ ball 0 R) : (p z).re ≤ M := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    rw [← norm_exp, hpw z hz, norm_mul]
    calc
      _ ≤ A * D := mul_le_mul (hbound z hz) hcenter (norm_nonneg _) hA0.le
      _ ≤ 2 * A * D := by nlinarith
  have hL := borelCaratheodory_zero hM hpd (fun z hz => hM' z hz) hR hw' hp0
  have hp_half : ‖p w‖ ≤ M / 2 := hL.trans <| by
    apply (div_le_iff₀ (show 0 < R - ‖w‖ by linarith)).mpr
    nlinarith [mul_nonneg (show 0 ≤ R - 5 * ‖w‖ by linarith) hM.le]
  have hinv : (g w)⁻¹ = (g 0)⁻¹ * exp (-p w) := by
    rw [← hpg w hw', mul_inv_rev, ← exp_neg]
  rw [hinv, norm_mul, norm_exp, neg_re]
  have hre : -(p w).re ≤ M / 2 := (neg_le_abs _).trans ((abs_re_le_norm _).trans hp_half)
  have he : Real.exp (M / 2) = (2 * A * D) ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hP)]
    congr 1
    dsimp [M]
    ring
  rw [← he]
  exact mul_le_mul hcenter (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le hD0.le


def vline (r t : ℝ) : ℂ := (r : ℂ) + (t : ℂ) * I

@[simp] lemma vline_re (r t : ℝ) : (vline r t).re = r := by simp [vline, mul_re]

@[simp] lemma vline_im (r t : ℝ) : (vline r t).im = t := by simp [vline, mul_im]

lemma norm_pure_im (t : ℝ) : ‖(t : ℂ) * I‖ = |t| := by simp [Real.norm_eq_abs]

def muC (n : ℕ) : ℂ := (μ n : ℂ)

lemma muC_zero : muC 0 = 0 := by simp [muC]

lemma mu_summable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable muC s :=
  ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs

lemma zetaInv_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    (riemannZeta s)⁻¹ = LSeries muC s := by
  have h := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at h
  exact (eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at h)).symm

lemma zetaInv_center_bound {c : ℝ} (hc : 1 < c) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ t : ℝ, ‖(riemannZeta (vline c t))⁻¹‖ ≤ D := by
  have hs : LSeriesSummable muC (c : ℂ) := mu_summable (by simpa using hc)
  let D := ∑' k : ℕ, ‖LSeries.term muC (c : ℂ) k‖
  have hD : 0 ≤ D := tsum_nonneg fun k => norm_nonneg _
  refine ⟨D + 1, by linarith, fun t => ?_⟩
  have ht : 1 < (vline c t).re := by simpa
  rw [zetaInv_eq_LSeries ht, LSeries]
  calc
    _ ≤ ∑' k, ‖LSeries.term muC (vline c t) k‖ :=
      norm_tsum_le_tsum_norm (mu_summable ht).norm
    _ = D := by simp only [D, LSeries.norm_term_eq, vline_re, ofReal_re]
    _ ≤ D + 1 := by linarith

lemma zetaG_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ zetaG s := by
  have hn : s ≠ 0 := by intro h; simp [h] at hs
  exact differentiable_riemannZeta₁.differentiableAt.div differentiableAt_id hn

lemma zetaG_mul {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    zetaG s = (s - 1) / s * riemannZeta s := by
  rw [riemannZeta_eq_inv_sub_mul h1, zetaG]
  field_simp [h0, sub_ne_zero.mpr h1]

lemma zetaG_ne_zero {s : ℂ} (hs : 0 < s.re) (h : s ≠ 1 → riemannZeta s ≠ 0) :
    zetaG s ≠ 0 := by
  by_cases h1 : s = 1
  · simp [zetaG, h1]
  have h0 : s ≠ 0 := by intro e; simp [e] at hs
  rw [zetaG_mul h0 h1]
  exact mul_ne_zero (div_ne_zero (sub_ne_zero.mpr h1) h0) (h h1)

lemma zetaG_bound {s : ℂ} (hs : 0 < s.re) :
    ‖zetaG s‖ ≤ 1 + ‖s - 1‖ * (1 / s.re) := by
  rw [zetaG_eq hs]
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖(s - 1) * fractAux s‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_one, norm_mul]
      gcongr
      exact fractAux_bound hs

def invZeta (s : ℂ) : ℂ := (s - 1) / s * (zetaG s)⁻¹

lemma invZeta_diff {s : ℂ} (hs : 0 < s.re) (hn : s ≠ 1 → riemannZeta s ≠ 0) :
    DifferentiableAt ℂ invZeta s := by
  have h0 : s ≠ 0 := by intro e; simp [e] at hs
  have hg := zetaG_diff hs
  have hgz := zetaG_ne_zero hs hn
  unfold invZeta
  fun_prop

lemma invZeta_eq {s : ℂ} (hs : 1 < s.re) : invZeta s = (riemannZeta s)⁻¹ := by
  have h0 : s ≠ 0 := by intro e; norm_num [e] at hs
  have h1 : s ≠ 1 := by intro e; norm_num [e] at hs
  rw [invZeta, zetaG_mul h0 h1, mul_inv_rev, mul_left_comm, mul_inv_cancel₀, mul_one]
  exact div_ne_zero (sub_ne_zero.mpr h1) h0

lemma abs_re_le_norm_of_nonneg {s : ℂ} (hs : 0 ≤ s.re) : s.re ≤ ‖s‖ :=
  (abs_of_nonneg hs) ▸ abs_re_le_norm s

-- The small displacement from the disc center makes the reciprocal growth integrable.
lemma invZeta_bound_strip {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)
    (hzeta : ∀ s : ℂ, σ < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ∃ a c K : ℝ, σ < a ∧ a < 1 ∧ 1 < c ∧ 0 ≤ K ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ c → ‖invZeta s‖ ≤ K * (1 + |s.im|) ^ (1 / 2 : ℝ) := by
  let R : ℝ := (1 - σ) / 2
  let ρ : ℝ := R / 10
  let a : ℝ := 1 - ρ
  let c : ℝ := 1 + ρ
  have hR : 0 < R := by dsimp [R]; linarith
  have hR' : R < 1 / 2 := by dsimp [R]; linarith
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have ha : σ < a := by dsimp [a, ρ, R]; linarith
  have hc : 1 < c := by dsimp [c]; linarith
  obtain ⟨B, hB, hb⟩ := zetaInv_center_bound hc
  let D : ℝ := (1 + 1 / ρ) * B
  have hD : 1 ≤ D := by
    dsimp [D]
    have hh : 1 ≤ 1 + 1 / ρ := le_add_of_nonneg_right (by positivity)
    simpa using mul_le_mul hh hB zero_le_one (by positivity : 0 ≤ 1 + 1 / ρ)
  refine ⟨a, c, 3 * (D * (6 * D) ^ (1 / 2 : ℝ)), ha, by dsimp [a]; linarith, hc,
    by positivity, fun s hs hsc => ?_⟩
  let z := vline c s.im
  let g := fun w : ℂ => zetaG (z + w)
  have hzr : z.re = c := vline_re _ _
  have hRe (w : ℂ) (hw : w ∈ ball 0 R) : σ < (z + w).re ∧ 1 / 2 < (z + w).re := by
    have hwR := mem_ball_zero_iff.mp hw
    have hw' : -R < w.re := by linarith [abs_re_le_norm w, neg_le_abs w.re]
    rw [add_re, hzr]
    dsimp [c]
    constructor
    · dsimp [R] at hw'
      linarith
    · linarith
  have hd : DifferentiableOn ℂ g (ball 0 R) := by
    intro w hw
    exact ((zetaG_diff (hσ.trans (hRe w hw).1)).comp w
      (differentiableAt_id.const_add z)).differentiableWithinAt
  have hn (w : ℂ) (hw : w ∈ ball 0 R) : g w ≠ 0 :=
    zetaG_ne_zero (hσ.trans (hRe w hw).1) (hzeta _ (hRe w hw).1)
  have hz1 : z - 1 = (ρ : ℂ) + (s.im : ℂ) * I := by
    dsimp [z, vline, c]
    push_cast
    ring
  have hzU : ‖z - 1‖ ≤ ρ + |s.im| := by
    rw [hz1]
    calc
      _ ≤ ‖(ρ : ℂ)‖ + ‖(s.im : ℂ) * I‖ := norm_add_le _ _
      _ = _ := by rw [norm_pure_im, norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  have hb' (w : ℂ) (hw : w ∈ ball 0 R) : ‖g w‖ ≤ 3 * (1 + |s.im|) := by
    have hwR := mem_ball_zero_iff.mp hw
    have hs' : 0 < (z + w).re := hσ.trans (hRe w hw).1
    have hwU : ‖z + w - 1‖ ≤ 1 + |s.im| := by
      have h := norm_add_le (z - 1) w
      rw [show z - 1 + w = z + w - 1 by ring] at h
      dsimp [ρ] at hzU
      linarith
    have hi : 1 / (z + w).re ≤ 2 := by
      apply (div_le_iff₀ hs').mpr
      linarith [(hRe w hw).2]
    calc
      ‖g w‖ ≤ 1 + ‖z + w - 1‖ * (1 / (z + w).re) := zetaG_bound hs'
      _ ≤ 1 + (1 + |s.im|) * 2 := by gcongr
      _ ≤ _ := by linarith [abs_nonneg s.im]
  have hc0 : ‖(g 0)⁻¹‖ ≤ D := by
    have h0 : z ≠ 0 := by
      intro h
      have hh := congrArg re h
      rw [hzr, zero_re] at hh
      linarith
    have h1 : z ≠ 1 := by
      intro h
      have hh := congrArg re h
      rw [hzr, one_re] at hh
      linarith
    have hL : ρ ≤ ‖z - 1‖ := by
      have h : (z - 1).re = ρ := by simp [hzr, c]
      have hh := abs_re_le_norm (z - 1)
      rw [h, abs_of_pos hρ] at hh
      exact hh
    have hu : ‖z‖ / ‖z - 1‖ ≤ 1 + 1 / ρ := by
      have hzn : 0 < ‖z - 1‖ := hρ.trans_le hL
      apply (div_le_iff₀ hzn).mpr
      have h := norm_add_le (z - 1) 1
      rw [sub_add_cancel, norm_one] at h
      have hmul : 1 ≤ (1 / ρ) * ‖z - 1‖ := by
        calc
          1 = (1 / ρ) * ρ := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)
      nlinarith
    change ‖(zetaG (z + 0))⁻¹‖ ≤ _
    rw [add_zero, zetaG_mul h0 h1, mul_inv_rev, norm_mul, inv_div, norm_div]
    dsimp only [D]
    rw [mul_comm]
    exact mul_le_mul hu (hb s.im) (norm_nonneg _) (by positivity)
  have hdiff : s - z = ((s.re - c : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [z]
  have hw : ‖s - z‖ ≤ R / 5 := by
    rw [hdiff, norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hsc)]
    dsimp [a, c, ρ] at hs ⊢
    linarith
  have he := inverse_small_ball hR hd hn (show 1 ≤ 3 * (1 + |s.im|) by linarith [abs_nonneg s.im])
    hD hb' hc0 hw
  change ‖(zetaG (z + (s - z)))⁻¹‖ ≤ _ at he
  rw [add_sub_cancel, show 2 * (3 * (1 + |s.im|)) * D = (6 * D) * (1 + |s.im|) by ring,
    Real.mul_rpow (by positivity) (by positivity)] at he
  have hsr : 1 / 2 < s.re := by dsimp [a, ρ] at hs; linarith
  have hnrm : 1 / 2 < ‖s‖ :=
    hsr.trans_le (abs_re_le_norm_of_nonneg (by linarith))
  have hratio : ‖(s - 1) / s‖ ≤ 3 := by
    rw [norm_div]
    exact (div_le_iff₀ (by linarith : 0 < ‖s‖)).mpr <| by
      have h := norm_sub_le s 1
      rw [norm_one] at h
      linarith
  rw [invZeta, norm_mul]
  calc
    _ ≤ 3 * (D * ((6 * D) ^ (1 / 2 : ℝ) * (1 + |s.im|) ^ (1 / 2 : ℝ))) :=
      mul_le_mul hratio he (norm_nonneg _) (by norm_num)
    _ = _ := by ring


-- An integrable envelope for the product of the reciprocal and the Perron kernel.
def height (t : ℝ) : ℝ := (1 + |t|) ^ (-(3 / 2 : ℝ))

lemma height_nonneg (t : ℝ) : 0 ≤ height t := Real.rpow_nonneg (by positivity) _

lemma height_integrable : Integrable height := by
  unfold height
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (E := ℝ) («μ» := volume) (show (Module.finrank ℝ ℝ : ℝ) <
      (3 / 2 : ℝ) by norm_num))

lemma height_tendsto : Tendsto height atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
    (tendsto_atTop_mono (fun t : ℝ => show t ≤ 1 + |t| by linarith [le_abs_self t]) tendsto_id)

def perronKernel (s : ℂ) : ℂ := (s * (s + 1))⁻¹

lemma rpow_half_div_sq {u : ℝ} (hu : 0 < u) :
    u ^ (1 / 2 : ℝ) * (u ^ (2 : ℕ))⁻¹ = u ^ (-(3 / 2 : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg hu.le, ← Real.rpow_add hu]
  norm_num

lemma kernel_product_bound {a K : ℝ} (ha : 0 < a) (hK : 0 ≤ K)
    {s f : ℂ} (hs : a ≤ s.re) (hf : ‖f‖ ≤ K * (1 + |s.im|) ^ (1 / 2 : ℝ)) :
    ‖f * perronKernel s‖ ≤ K * (1 + 1 / a)^2 * height s.im := by
  let C : ℝ := 1 + 1 / a
  have hC : 0 < C := by dsimp [C]; positivity
  have hb (z : ℂ) (hz : a ≤ z.re) : (1 + |z.im|) / C ≤ ‖z‖ := by
    have ha' : a ≤ ‖z‖ := hz.trans (abs_re_le_norm_of_nonneg (ha.le.trans hz))
    have h := mul_le_mul_of_nonneg_left ha' (show 0 ≤ 1 / a by positivity)
    have he : 1 / a * a = 1 := by field_simp
    rw [he] at h
    apply (div_le_iff₀ hC).mpr
    dsimp [C]
    linarith [abs_im_le_norm z]
  have h1 := hb s hs
  have h2 := hb (s + 1) (by simp; linarith)
  rw [add_im, one_im, add_zero] at h2
  have hx : 0 < (1 + |s.im|) / C := by positivity
  have hprod : ((1 + |s.im|) / C)^2 ≤ ‖s‖ * ‖s + 1‖ := by
    simpa only [pow_two] using mul_le_mul h1 h2 hx.le (norm_nonneg s)
  have hk : ‖perronKernel s‖ ≤ C^2 / (1 + |s.im|)^2 := by
    rw [perronKernel, norm_inv, norm_mul, ← inv_div, ← div_pow]
    exact (inv_le_inv₀
      ((pow_pos hx _).trans_le hprod) (pow_pos hx _)).mpr hprod
  rw [norm_mul]
  calc
    _ ≤ (K * (1 + |s.im|) ^ (1 / 2 : ℝ)) * (C^2 / (1 + |s.im|)^2) :=
      mul_le_mul hf hk (norm_nonneg _) (by positivity)
    _ = _ := by
      change _ = K * C^2 * height s.im
      rw [height, ← rpow_half_div_sq (show 0 < 1 + |s.im| by positivity), div_eq_mul_inv]
      ring

lemma line_cont {f : ℂ → ℂ} {r : ℝ}
    (hd : ∀ t : ℝ, DifferentiableAt ℂ f (vline r t)) :
    Continuous (fun t : ℝ => f (vline r t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (hd t).continuousAt.comp (show ContinuousAt (vline r) t by unfold vline; fun_prop)

lemma line_int_bound {f : ℂ → ℂ} {r K : ℝ}
    (hd : ∀ t : ℝ, DifferentiableAt ℂ f (vline r t))
    (hbound : ∀ t : ℝ, ‖f (vline r t)‖ ≤ K * height t) :
    Integrable (fun t : ℝ => f (vline r t)) :=
  (height_integrable.const_mul K).mono' (line_cont hd).aestronglyMeasurable
    (Eventually.of_forall hbound)

lemma kernel_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ perronKernel s := by
  have h0 : s ≠ 0 := by intro e; simp [e] at hs
  have h1 : s + 1 ≠ 0 := by
    intro e
    have h := congrArg re e
    simp at h
    linarith
  unfold perronKernel
  exact (differentiableAt_id.mul (differentiableAt_id.add_const 1)).inv (mul_ne_zero h0 h1)

lemma kernel_line_bound {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ‖perronKernel (vline c t)‖ ≤ (1 + 1 / c)^2 * height t := by
  have h := kernel_product_bound hc (K := 1) zero_le_one (s := vline c t)
    (f := 1) (by simp) (by
      simp only [vline_im, norm_one, one_mul]
      exact Real.one_le_rpow (le_add_of_nonneg_right (abs_nonneg t)) (by norm_num))
  simpa using h

-- Apply Cauchy–Goursat and send the two horizontal edges to infinity.
lemma vertical_shift {a c K : ℝ} (hac : a ≤ c) {f : ℂ → ℂ}
    (hd : ∀ s : ℂ, a ≤ s.re → s.re ≤ c → DifferentiableAt ℂ f s)
    (hbound : ∀ s : ℂ, a ≤ s.re → s.re ≤ c → ‖f s‖ ≤ K * height s.im) :
    (∫ t : ℝ, f (vline a t)) = ∫ t : ℝ, f (vline c t) := by
  have hi (r : ℝ) (hr : r ∈ Icc a c) : Integrable (fun t : ℝ => f (vline r t)) := by
    apply line_int_bound (K := K)
    · intro t
      exact hd _ (by simpa using hr.1) (by simpa using hr.2)
    · intro t
      simpa using hbound (vline r t) (by simpa using hr.1) (by simpa using hr.2)
  have hv (r : ℝ) (hr : r ∈ Icc a c) :
      Tendsto (fun T : ℝ => ∫ t in -T..T, f (vline r t)) atTop (𝓝 (∫ t : ℝ, f (vline r t))) :=
    intervalIntegral_tendsto_integral (hi r hr) tendsto_neg_atTop_atBot tendsto_id
  have hH (t : ℝ) : ‖∫ r in a..c, f (vline r t)‖ ≤ K * height t * |c - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    have h := uIoc_subset_uIcc hr
    rw [uIcc_of_le hac] at h
    simpa using hbound (vline r t) (by simpa using h.1) (by simpa using h.2)
  have hlim : Tendsto (fun T : ℝ => K * height T * |c - a|) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (height_tendsto.const_mul K).mul_const |c - a|
  have ht : Tendsto (fun T : ℝ => ∫ r in a..c, f (vline r T)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hH hlim)
  have hb : Tendsto (fun T : ℝ => ∫ r in a..c, f (vline r (-T))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ => norm_nonneg _)
      (fun T => by simpa only [height, abs_neg] using hH (-T)) hlim
  have hrect (T : ℝ) (_hT : 0 ≤ T) :
      (∫ r in a..c, f (vline r (-T))) - (∫ r in a..c, f (vline r T)) +
      I • (∫ t in -T..T, f (vline c t)) - I • (∫ t in -T..T, f (vline a t)) = 0 := by
    have h := integral_boundary_rect_eq_zero_of_differentiableOn f (vline a (-T)) (vline c T)
      (by
        intro s hs
        have hs' := hs.1
        simp only [vline_re, uIcc_of_le hac] at hs'
        exact (hd s hs'.1 hs'.2).differentiableWithinAt)
    simp only [vline_re, vline_im] at h
    simpa only [vline] using h
  have hL :=
    ((hb.sub ht).add ((hv c ⟨hac, le_rfl⟩).const_smul I)).sub ((hv a ⟨le_rfl, hac⟩).const_smul I)
  have hr : (fun T : ℝ => (∫ r in a..c, f (vline r (-T))) - (∫ r in a..c, f (vline r T)) +
      I • (∫ t in -T..T, f (vline c t)) - I • (∫ t in -T..T, f (vline a t))) =ᶠ[atTop] fun _ => 0 :=
    (eventually_ge_atTop 0).mono hrect
  have he := tendsto_nhds_unique hL (tendsto_const_nhds.congr' hr.symm)
  simp only [sub_self, zero_add, sub_eq_zero] at he
  exact mul_left_cancel₀ I_ne_zero he.symm


def tent (t : ℝ) : ℂ := (↑(max (1 - t) 0 : ℝ) : ℂ)

lemma tent_cont : Continuous tent := by unfold tent; fun_prop

-- The first smoothed Perron kernel is the Mellin transform of the tent function.
lemma tent_mellin {s : ℂ} (hs : 0 < s.re) : HasMellin tent s (perronKernel s) := by
  have h1 := hasMellin_one_Ioc hs
  have h2 := hasMellin_cpow_Ioc 1 (s := s) (by simp; linarith)
  let f : ℝ → ℂ := fun t =>
    (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) t -
    (Ioc (0 : ℝ) 1).indicator (fun u => (u : ℂ) ^ (1 : ℂ)) t
  have hf : HasMellin f s (1 / s - 1 / (s + 1)) := by
    have hh := hasMellin_sub h1.1 h2.1
    rwa [h1.2, h2.2] at hh
  have he : EqOn tent f (Ioi 0) := by
    intro t ht
    have ht' : 0 < t := mem_Ioi.mp ht
    by_cases h : t ≤ 1
    · simp [f, tent, ht', h]
    · simp [f, tent, h, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  have he' : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • tent t)
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t) (Ioi 0) :=
    fun t ht => by dsimp only; rw [he ht]
  have h0 : s ≠ 0 := by intro h; simp [h] at hs
  have h10 : s + 1 ≠ 0 := by
    intro e
    have hh := congrArg re e
    simp at hh
    linarith
  refine ⟨(integrableOn_congr_fun he' measurableSet_Ioi).mpr hf.1, ?_⟩
  calc
    mellin tent s = mellin f s := setIntegral_congr_fun measurableSet_Ioi he'
    _ = 1 / s - 1 / (s + 1) := hf.2
    _ = perronKernel s := by
      rw [perronKernel]
      field_simp [h0, h10]
      ring

lemma mellinInv_kernel {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    mellinInv c perronKernel y = tent y := by
  have hv : VerticalIntegrable perronKernel c :=
    line_int_bound (fun t => kernel_diff (by simpa using hc)) (kernel_line_bound hc)
  have he (t : ℝ) : mellin tent (vline c t) = perronKernel (vline c t) :=
    (tent_mellin (by simpa using hc)).2
  have hF : VerticalIntegrable (mellin tent) c := by
    change Integrable (fun t : ℝ => mellin tent (vline c t))
    simp_rw [he]
    exact hv
  have h := mellinInv_mellin_eq c tent hy (tent_mellin (by simpa using hc)).1 hF
    tent_cont.continuousAt
  change (1 / (2 * Real.pi) : ℝ) •
    (∫ t : ℝ, (y : ℂ) ^ (-(vline c t)) * mellin tent (vline c t)) = tent y at h
  simp_rw [he] at h
  exact h

lemma weight_diff {y : ℝ} (hy : 0 < y) :
    Differentiable ℂ (fun s : ℂ => (y : ℂ) ^ (-s)) := by
  simp_rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy.ne')]
  fun_prop

def zetaKernel (s : ℂ) : ℂ := invZeta s * perronKernel s

/-- The smoothed Perron identity for the Möbius series. Compare Hildebrand,
Introduction to Analytic Number Theory, Theorem 4.16. Here the kernel is inverted
with Mathlib's Mellin inversion and the absolutely convergent series is integrated termwise. -/
lemma mellinInv_mu {c y : ℝ} (hc : 1 < c) (hy : 0 < y) :
    mellinInv c zetaKernel y = ∑' k : ℕ, muC k * tent ((k : ℝ) * y) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  let g (k : ℕ) (t : ℝ) :=
    (y : ℂ) ^ (-(vline c t)) * LSeries.term muC (vline c t) k * perronKernel (vline c t)
  have hform (k : ℕ) (t : ℝ) :
      g k t = muC k * (((k : ℝ) * y : ℝ) : ℂ) ^ (-(vline c t)) * perronKernel (vline c t) := by
    dsimp only [g]
    rw [LSeries.term_def₀ muC_zero, ofReal_mul, mul_cpow_ofReal_nonneg (Nat.cast_nonneg k) hy.le,
      ofReal_natCast]
    ring
  let D (k : ℕ) := y ^ (-c) * ‖LSeries.term muC (c : ℂ) k‖ * (1 + 1 / c)^2
  have hB (k : ℕ) (t : ℝ) : ‖g k t‖ ≤ D k * height t := by
    have hn : ‖LSeries.term muC (vline c t) k‖ = ‖LSeries.term muC (c : ℂ) k‖ := by
      simp only [LSeries.norm_term_eq, vline_re, ofReal_re]
    simp only [g, norm_mul, norm_cpow_eq_rpow_re_of_pos hy, neg_re, vline_re, hn]
    exact (mul_le_mul_of_nonneg_left (kernel_line_bound hc0 t) (by positivity)).trans_eq (by
      simp only [D, mul_assoc])
  have hI (k : ℕ) : Integrable (g k) := by
    by_cases hk : k = 0
    · simp [g, hk]
    have hky : 0 < (k : ℝ) * y := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) hy
    have hg : Continuous (g k) := by
      rw [funext (hform k)]
      exact line_cont (f := fun s =>
        muC k * (((k : ℝ) * y : ℝ) : ℂ) ^ (-s) * perronKernel s) fun t =>
        ((weight_diff hky).differentiableAt.const_mul _).mul (kernel_diff (by simpa using hc0))
    exact (height_integrable.const_mul (D k)).mono' hg.aestronglyMeasurable
      (Eventually.of_forall (hB k))
  have hS : Summable (fun k : ℕ => ∫ t : ℝ, ‖g k t‖) := by
    have hsum : Summable D := ((mu_summable (by simpa using hc : 1 < (c : ℂ).re)).norm.mul_left
      (y ^ (-c))).mul_right ((1 + 1 / c)^2)
    refine (hsum.mul_right (∫ t : ℝ, height t)).of_nonneg_of_le
      (fun k => integral_nonneg (fun _ => norm_nonneg _)) (fun k => ?_)
    rw [← integral_const_mul]
    exact integral_mono (hI k).norm (height_integrable.const_mul (D k)) (hB k)
  have hsum (t : ℝ) :
      (∑' k : ℕ, g k t) = (y : ℂ) ^ (-(vline c t)) * zetaKernel (vline c t) := by
    have hs : 1 < (vline c t).re := by simpa using hc
    simp only [g, tsum_mul_right, tsum_mul_left, zetaKernel, invZeta_eq hs, zetaInv_eq_LSeries hs,
      mul_assoc]
    rfl
  have hterm (k : ℕ) :
      (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, g k t) = muC k * tent ((k : ℝ) * y) := by
    by_cases hk : k = 0
    · simp [g, hk, muC_zero]
    have hky : 0 < (k : ℝ) * y := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) hy
    rw [← mellinInv_kernel hc0 hky]
    change (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, g k t) =
      muC k * ((1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ,
        (((k : ℝ) * y : ℝ) : ℂ) ^ (-(vline c t)) * perronKernel (vline c t)))
    simp_rw [hform, mul_assoc, integral_const_mul, mul_smul_comm]
  change (1 / (2 * Real.pi) : ℝ) •
    (∫ t : ℝ, (y : ℂ) ^ (-(vline c t)) * zetaKernel (vline c t)) = _
  simp_rw [← hsum]
  rw [← integral_tsum_of_summable_integral_norm hI hS, ← tsum_const_smul'']
  exact tsum_congr hterm


lemma mellinInv_mu_bound {σ a c K : ℝ} (hσ : 0 < σ) (ha : σ < a) (hac : a ≤ c) (hK : 0 ≤ K)
    (hz : ∀ s : ℂ, σ < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (hstrip : ∀ s : ℂ, a ≤ s.re → s.re ≤ c → ‖invZeta s‖ ≤ K * (1 + |s.im|) ^ (1 / 2 : ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, 0 < y → y ≤ 1 → ‖mellinInv c zetaKernel y‖ ≤ B * y ^ (-a) := by
  have ha0 := hσ.trans ha
  let A : ℝ := K * (1 + 1 / a)^2
  have hA : 0 ≤ A := by positivity
  let p : ℝ := 1 / (2 * Real.pi)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hJ : 0 ≤ ∫ t : ℝ, height t := integral_nonneg height_nonneg
  refine ⟨p * A * (∫ t : ℝ, height t), by positivity, fun y hy hy1 => ?_⟩
  let f : ℂ → ℂ := fun s => (y : ℂ) ^ (-s) * zetaKernel s
  have hd (s : ℂ) (hs : a ≤ s.re) (_ : s.re ≤ c) : DifferentiableAt ℂ f s := by
    have hsa : σ < s.re := ha.trans_le hs
    exact (weight_diff hy).differentiableAt.mul <|
      (invZeta_diff (hσ.trans hsa) (hz s hsa)).mul (kernel_diff (ha0.trans_le hs))
  have hP (s : ℂ) (hs : a ≤ s.re) (hsc : s.re ≤ c) : ‖zetaKernel s‖ ≤ A * height s.im :=
    kernel_product_bound ha0 hK hs (hstrip s hs hsc)
  have hF (s : ℂ) (hs : a ≤ s.re) (hsc : s.re ≤ c) : ‖f s‖ ≤ (y ^ (-c) * A) * height s.im := by
    dsimp only [f]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hy, neg_re, mul_assoc]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hy hy1 (neg_le_neg hsc))
      (hP s hs hsc) (norm_nonneg _) (by positivity)
  have hshift := vertical_shift hac hd hF
  have hline (t : ℝ) : ‖f (vline a t)‖ ≤ (y ^ (-a) * A) * height t := by
    have h := hP (vline a t) (by simp) (by simpa using hac)
    dsimp only [f]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hy, neg_re, vline_re, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using h) (by positivity)
  change ‖p • (∫ t : ℝ, f (vline c t))‖ ≤ _
  rw [← hshift, norm_smul, Real.norm_of_nonneg hp]
  calc
    _ ≤ p * (∫ t : ℝ, (y ^ (-a) * A) * height t) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le
        (height_integrable.const_mul _) (Eventually.of_forall hline)) hp
    _ = _ := by rw [integral_const_mul]; ring

-- Each k occurs once for every j from k through n.
lemma triangular_sum (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.Ioc 0 n, ∑ k ∈ Finset.Ioc 0 j, f k) =
      ∑ k ∈ Finset.Ioc 0 n, ((n : ℝ) + 1 - k) * f k := by
  calc
    _ = ∑ j ∈ Finset.Ioc 0 n, ∑ k ∈ Finset.Ioc 0 n, if k ≤ j then f k else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_Ioc.mp hj
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      omega
    _ = ∑ k ∈ Finset.Ioc 0 n, ∑ j ∈ Finset.Ioc 0 n, if k ≤ j then f k else 0 := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_Ioc.mp hk
      have h : (Finset.Ioc 0 n).filter (k ≤ ·) = Finset.Icc k n := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
        omega
      rw [← Finset.sum_filter, h, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
        Nat.cast_sub (by omega : k ≤ n + 1), Nat.cast_add, Nat.cast_one]

lemma mean_eq_weighted (n : ℕ) :
    ((∑ j ∈ Finset.Ioc 0 n, ∑ k ∈ Finset.Ioc 0 j, (μ k : ℝ) : ℝ) : ℂ) =
      (((n : ℝ) + 1 : ℝ) : ℂ) * ∑' k : ℕ, muC k * tent ((k : ℝ) * ((n : ℝ) + 1)⁻¹) := by
  let x : ℝ := (n : ℝ) + 1
  have hx : 0 < x := by dsimp [x]; positivity
  change _ = (x : ℂ) * ∑' k : ℕ, muC k * tent ((k : ℝ) * x⁻¹)
  have hz (k : ℕ) (hk : k ∉ Finset.Ioc 0 n) : muC k * tent ((k : ℝ) * x⁻¹) = 0 := by
    by_cases hk0 : k = 0
    · simp [hk0, muC_zero]
    have hkn : n + 1 ≤ k := by simp [Finset.mem_Ioc] at hk; omega
    have h : x ≤ (k : ℝ) := by
      dsimp [x]
      exact_mod_cast hkn
    have hh : 1 ≤ (k : ℝ) * x⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (one_le_div₀ hx).mpr h
    simp [tent, max_eq_right (sub_nonpos.mpr hh)]
  rw [tsum_eq_sum hz, triangular_sum, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := (Finset.mem_Ioc.mp hk).2
  have hkn' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hle : (k : ℝ) * x⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one₀ hx).mpr (hkn'.trans (by dsimp [x]; linarith))
  have hxw : x * max (1 - (k : ℝ) * x⁻¹) 0 = (n : ℝ) + 1 - k := by
    rw [max_eq_left (sub_nonneg.mpr hle)]
    change x * (1 - (k : ℝ) * x⁻¹) = x - k
    field_simp
  calc
    _ = ((x * max (1 - (k : ℝ) * x⁻¹) 0 : ℝ) : ℂ) * muC k := by
      rw [hxw, Complex.ofReal_mul, muC, Complex.ofReal_intCast]
    _ = _ := by rw [Complex.ofReal_mul, tent]; ring

lemma first_mean_bound (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hz : ∀ s : ℂ, σ < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ∃ b C : ℝ, 0 ≤ b ∧ b < 2 ∧ 0 ≤ C ∧ ∀ n : ℕ,
      |∑ j ∈ Finset.Ioc 0 n, ∑ k ∈ Finset.Ioc 0 j, (μ k : ℝ)| ≤ C * (n : ℝ) ^ b := by
  obtain ⟨a, c, K, ha, ha1, hc, hK, hs⟩ := invZeta_bound_strip hσ hσ1 hz
  obtain ⟨B, hB, hb⟩ := mellinInv_mu_bound hσ ha (ha1.trans hc).le hK hz hs
  let b : ℝ := 1 + a
  have hb0 : 0 ≤ b := by dsimp [b]; linarith
  refine ⟨b, B * (2 : ℝ) ^ b, hb0, by dsimp [b]; linarith, by positivity, fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    simp only [Finset.Ioc_self, Finset.sum_empty, abs_zero]
    positivity
  let x : ℝ := (n : ℝ) + 1
  have hx1 : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hy : 0 < x⁻¹ := inv_pos.mpr hx
  have h := hb x⁻¹ hy (inv_le_one_of_one_le₀ hx1)
  rw [mellinInv_mu hc hy] at h
  have htwo : x ≤ 2 * (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
    dsimp [x]
    linarith
  calc
    _ = ‖((∑ j ∈ Finset.Ioc 0 n, ∑ k ∈ Finset.Ioc 0 j, (μ k : ℝ) : ℝ) : ℂ)‖ := by
      rw [norm_real, Real.norm_eq_abs]
    _ = x * ‖∑' k : ℕ, muC k * tent ((k : ℝ) * x⁻¹)‖ := by
      rw [mean_eq_weighted, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hx]
    _ ≤ x * (B * (x⁻¹) ^ (-a)) := mul_le_mul_of_nonneg_left h hx.le
    _ = B * x ^ b := by
      rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le, inv_inv]
      calc
        _ = B * (x ^ (1 : ℝ) * x ^ a) := by rw [Real.rpow_one]; ring
        _ = _ := by rw [← Real.rpow_add hx]
    _ ≤ B * (2 * (n : ℝ)) ^ b :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le htwo hb0) hB
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]; ring

end

end PowerfulMertens

theorem OMA.solution : OMA.R_PowerfulNumbersDensity_error_term_improvement_R1_H1_R1.H2 := by
  exact PowerfulMertens.first_mean_bound
