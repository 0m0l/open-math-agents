import OMAStatements.S_mo_467990

open OMA.S_mo_467990
open Real Filter Topology Set MeasureTheory

namespace OMA.P_mo_467990

noncomputable def s (n : ℕ) : ℝ := √(n : ℝ)

lemma spos {n : ℕ} (hn : 0 < n) : 0 < s n := by
  unfold s
  positivity

lemma ssq (n : ℕ) : s n ^ 2 = n := Real.sq_sqrt (by positivity)

lemma slim : Tendsto s atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

lemma arglim (x : ℝ) : Tendsto (fun n => x / s n) atTop (𝓝 0) :=
  slim.const_div_atTop x

lemma coslim (x : ℝ) :
    Tendsto (fun n => cos (x / s n) ^ (n - 1)) atTop (𝓝 (exp (-(x ^ 2 / 2)))) := by
  by_cases hx : x = 0
  · simp [hx]
  have ht : Tendsto (fun n => x / s n / 2) atTop (𝓝 0) := by
    simpa using (arglim x).div_const 2
  have hn : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have ht' : Tendsto (fun n => x / s n / 2) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, hn.mono ?_⟩
    intro n hn
    simpa using div_ne_zero (div_ne_zero hx (spos hn).ne') (by norm_num : (2:ℝ) ≠ 0)
  have hd := (Real.hasDerivAt_sin 0).tendsto_slope_zero
  have hr : Tendsto (fun n => (x / s n / 2)⁻¹ * sin (x / s n / 2)) atTop (𝓝 1) := by
    simpa only [zero_add, sin_zero, sub_zero, cos_zero, smul_eq_mul, Function.comp_apply, Function.comp_def] using hd.comp ht'
  have hs : Tendsto (fun n => s n * sin (x / s n / 2)) atTop (𝓝 (x / 2)) := by
    have hm := hr.const_mul (x / 2)
    simp only [mul_one] at hm
    refine hm.congr' (hn.mono fun n hn => ?_)
    field_simp [(spos hn).ne', hx]
  have hp : Tendsto (fun n : ℕ => (n:ℝ) * (cos (x / s n) - 1)) atTop
      (𝓝 (-(x ^ 2 / 2))) := by
    have hm := (hs.pow 2).const_mul (-2 : ℝ)
    convert hm using 1
    · ext n
      rw [show x / s n = 2 * (x / s n / 2) by ring, Real.cos_two_mul_eq_one_sub,
        mul_pow, ssq]
      ring
    · ring
  have hpow := Real.tendsto_one_add_pow_exp_of_tendsto hp
  have hc : Tendsto (fun n => cos (x / s n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_cos.continuousAt.tendsto.comp (arglim x)
  have hq := hpow.div hc (by norm_num : (1:ℝ) ≠ 0)
  simp only [div_one] at hq
  refine hq.congr' ((hn.and (hc.eventually_ne (by norm_num : (1:ℝ) ≠ 0))).mono ?_)
  intro n ⟨hn, hc⟩
  change (1 + (cos (x / s n) - 1)) ^ n / cos (x / s n) = _
  rw [show 1 + (cos (x / s n) - 1) = cos (x / s n) by ring]
  have he : n - 1 + 1 = n := by omega
  calc
    _ = cos (x / s n) ^ (n - 1 + 1) / cos (x / s n) := by rw [he]
    _ = _ := by rw [pow_succ, mul_div_cancel_right₀ _ hc]

def region (n : ℕ) : Set ℝ := Ioc (-(s n * (π / 2))) (s n * (π / 2))

noncomputable def kernel (h : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  (region n).indicator (fun x => h x * cos (x / s n) ^ (n - 1))

lemma boundpow {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ region n) :
    |cos (x / s n) ^ (n - 1)| ≤ exp (-(1 / π ^ 2) * x ^ 2) := by
  have hn' : 0 < n := by omega
  have hs := spos hn'
  have hl : -(π / 2) ≤ x / s n := (le_div_iff₀ hs).mpr (by
    have := hx.1
    simp only [region, mem_Ioc] at hx
    linarith)
  have hu : x / s n ≤ π / 2 := (div_le_iff₀ hs).mpr (by
    have := hx.2
    simpa [mul_comm] using this)
  have hc := Real.cos_nonneg_of_mem_Icc ⟨hl, hu⟩
  have hb := Real.cos_le_one_sub_mul_cos_sq (x := x / s n)
    (abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have he : cos (x / s n) ≤ exp (-(2 / π ^ 2) * (x / s n) ^ 2) := by
    linarith [Real.add_one_le_exp (-(2 / π ^ 2) * (x / s n) ^ 2)]
  rw [abs_of_nonneg (pow_nonneg hc _)]
  apply (pow_le_pow_left₀ hc he _).trans
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hcast : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hsub : ((n - 1 : ℕ) : ℝ) = n - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hsub, div_pow, ssq]
  have hp := Real.pi_pos
  have hnpos : 0 < (n:ℝ) := by positivity
  have haux : 0 ≤ ((n:ℝ) - 2) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  field_simp [hp.ne', hnpos.ne']
  nlinarith

lemma integral_limit (h : ℝ → ℝ) (hh : Continuous h) {C : ℝ}
    (hC : ∀ x, |h x| ≤ C) :
    Tendsto (fun n => ∫ x, kernel h n x) atTop
      (𝓝 (∫ x, h x * exp (-(x ^ 2 / 2)))) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ => C * exp (-(1 / π ^ 2) * x ^ 2))
  · exact Eventually.of_forall fun n =>
      ((hh.mul ((Real.continuous_cos.comp (continuous_id.div_const (s n))).pow
        (n - 1))).measurable.indicator measurableSet_Ioc).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    apply ae_of_all
    intro x
    by_cases hx : x ∈ region n
    · rw [kernel, indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hC x) (boundpow hn hx) (abs_nonneg _) hC0
    · simp [kernel, indicator_of_notMem hx, mul_nonneg hC0 (Real.exp_nonneg _)]
  · exact (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / π ^ 2)).const_mul C
  · apply ae_of_all
    intro x
    have ha := arglim x
    have hpos : (0:ℝ) < π / 2 := by positivity
    have hm : ∀ᶠ n in atTop, x ∈ region n := by
      filter_upwards [ha.eventually_const_lt (neg_lt_zero.mpr hpos),
        ha.eventually_lt_const hpos, eventually_gt_atTop (0:ℕ)] with n hl hu hn
      change -(π / 2) < x / s n at hl
      change x / s n < π / 2 at hu
      change -(s n * (π / 2)) < x ∧ x ≤ s n * (π / 2)
      exact ⟨by linarith [(lt_div_iff₀ (spos hn)).mp hl],
        by linarith [(div_lt_iff₀ (spos hn)).mp hu]⟩
    exact ((coslim x).const_mul (h x)).congr' (hm.mono fun n hn => by
      simp [kernel, hn])

lemma integral_eq (h : ℝ → ℝ) {n : ℕ} (hn : 0 < n) :
    (∫ x, kernel h n x) =
      s n * ∫ r in (0:ℝ)..π, h (s n * (r - π / 2)) * sin r ^ (n - 1) := by
  rw [kernel, region, integral_indicator measurableSet_Ioc]
  have hs := spos hn
  rw [← intervalIntegral.integral_of_le (by linarith [mul_pos hs Real.pi_div_two_pos])]
  have he := intervalIntegral.smul_integral_comp_mul_sub
    (a := (0:ℝ)) (b := π) (fun x => h x * cos (x / s n) ^ (n - 1)) (s n) (s n * (π / 2))
  simp only [smul_eq_mul, mul_zero, zero_sub] at he
  rw [show s n * π - s n * (π / 2) = s n * (π / 2) by ring] at he
  rw [← he]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  dsimp only
  rw [← mul_sub, mul_div_cancel_left₀ _ hs.ne', Real.cos_sub_pi_div_two]

end OMA.P_mo_467990

open OMA.P_mo_467990

theorem OMA.solution : type_of% @OMA.S_mo_467990.main := by
  intro h hh ⟨C, hC⟩
  have ha := integral_limit h hh hC
  have hb := integral_limit (fun _ => (1:ℝ)) continuous_const (C := 1) (by simp)
  simp only [one_mul] at hb
  have hz : (∫ x : ℝ, exp (-(x ^ 2 / 2))) ≠ 0 := by
    have he : (fun x : ℝ => exp (-(x ^ 2 / 2))) = fun x => exp (-(1/2) * x^2) := by
      ext x
      congr 1
      ring
    rw [he, integral_gaussian]
    positivity
  refine (ha.div hb hz).congr' ((eventually_gt_atTop (0:ℕ)).mono fun n hn => ?_)
  simp only [Pi.div_apply]
  rw [integral_eq h hn, integral_eq (fun _ => (1:ℝ)) hn]
  simp only [one_mul]
  exact mul_div_mul_left _ _ (spos hn).ne'
