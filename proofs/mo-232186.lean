import OMAStatements.S_mo_232186

open OMA.S_mo_232186

namespace OMA.P_mo_232186

open Complex MeasureTheory Filter Set Topology
open scoped Real

/-! ### Section 1: Basic geometry of dirUp and dirDown -/

lemma dirUp_eq : dirUp = Complex.exp ((Real.pi / 4 : ℝ) * I) := by
  simp [dirUp]

lemma dirDown_eq : dirDown = Complex.exp (-(Real.pi / 4 : ℝ) * I) := by
  simp [dirDown]

lemma dirUp_re : dirUp.re = Real.cos (Real.pi / 4) := by
  rw [dirUp_eq, Complex.exp_ofReal_mul_I_re]

lemma dirUp_im : dirUp.im = Real.sin (Real.pi / 4) := by
  rw [dirUp_eq, Complex.exp_ofReal_mul_I_im]

lemma dirUp_re_pos : 0 < dirUp.re := by
  rw [dirUp_re]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

lemma dirUp_im_pos : 0 < dirUp.im := by
  rw [dirUp_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

lemma dirUp_re_eq_im : dirUp.re = dirUp.im := by
  rw [dirUp_re, dirUp_im, Real.cos_pi_div_four, Real.sin_pi_div_four]

lemma dirUp_re_sq : dirUp.re ^ 2 = 1 / 2 := by
  rw [dirUp_re, Real.cos_pi_div_four]
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma norm_dirUp : ‖dirUp‖ = 1 := by
  rw [dirUp_eq, Complex.norm_exp_ofReal_mul_I]

lemma norm_dirDown : ‖dirDown‖ = 1 := by
  rw [dirDown_eq]
  have : -((Real.pi / 4 : ℝ) : ℂ) * I = ((-(Real.pi / 4) : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma conj_dirUp : starRingEnd ℂ dirUp = dirDown := by
  rw [dirUp_eq, dirDown_eq, ← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

lemma ray_neg_mem_slitPlane {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    (a : ℂ) - (s : ℂ) * dirUp ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · left
    simp [ha]
  · right
    simp only [sub_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_sub]
    exact neg_ne_zero.mpr (mul_pos hs_pos dirUp_im_pos).ne'

lemma ray_neg_down_mem_slitPlane {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    (a : ℂ) - (s : ℂ) * dirDown ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · left
    simp [ha]
  · right
    have hdim : dirDown.im = -dirUp.im := by
      rw [← conj_dirUp, Complex.conj_im]
    simp only [sub_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_sub, hdim, mul_neg,
      neg_neg]
    exact (mul_pos hs_pos dirUp_im_pos).ne'

lemma norm_sub_mul_dirUp_ge {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    a / Real.sqrt 2 ≤ ‖(a : ℂ) - (s : ℂ) * dirUp‖ := by
  have hsq : (a / Real.sqrt 2) ^ 2 ≤ ‖(a : ℂ) - (s : ℂ) * dirUp‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero,
      sub_im, mul_im, add_zero, zero_sub, neg_mul, mul_neg, neg_neg]
    have hre : dirUp.re = dirUp.im := dirUp_re_eq_im
    have hre2 : dirUp.re ^ 2 = 1 / 2 := dirUp_re_sq
    have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hdiv : (a / Real.sqrt 2) ^ 2 = a ^ 2 / 2 := by
      rw [div_pow, hsqrt2]
    rw [hdiv, ← hre]
    nlinarith [sq_nonneg (s * dirUp.re - a / 2)]
  have h1 : 0 ≤ a / Real.sqrt 2 := div_nonneg ha (Real.sqrt_nonneg 2)
  nlinarith [norm_nonneg ((a : ℂ) - (s : ℂ) * dirUp)]

lemma norm_sub_mul_dirDown_ge {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    a / Real.sqrt 2 ≤ ‖(a : ℂ) - (s : ℂ) * dirDown‖ := by
  have hconj : starRingEnd ℂ ((a : ℂ) - (s : ℂ) * dirUp) = (a : ℂ) - (s : ℂ) * dirDown := by
    simp [conj_dirUp]
  rw [← hconj, Complex.norm_conj]
  exact norm_sub_mul_dirUp_ge ha s

lemma norm_sub_mul_dirUp_ge_im {a s : ℝ} (hs : 0 ≤ s) :
    s * dirUp.im ≤ ‖(a : ℂ) - (s : ℂ) * dirUp‖ := by
  have h1 : |((a : ℂ) - (s : ℂ) * dirUp).im| ≤ ‖(a : ℂ) - (s : ℂ) * dirUp‖ :=
    Complex.abs_im_le_norm _
  have h2 : ((a : ℂ) - (s : ℂ) * dirUp).im = -(s * dirUp.im) := by
    simp
  rw [h2, abs_neg, abs_of_nonneg (mul_nonneg hs dirUp_im_pos.le)] at h1
  exact h1

lemma log_cpow_half {z : ℂ} (hz : z ≠ 0) :
    Complex.log (z ^ (1 / 2 : ℂ)) = (1 / 2 : ℂ) * Complex.log z := by
  rw [Complex.cpow_def_of_ne_zero hz, mul_comm (Complex.log z)]
  apply Complex.log_exp
  · simp only [one_div, mul_im, inv_re, re_ofNat, normSq_ofNat, div_self_mul_self',
      inv_im, im_ofNat, neg_zero, zero_div, zero_mul, add_zero, Complex.log_im]
    have := Complex.neg_pi_lt_arg z
    linarith [Real.pi_pos]
  · simp only [one_div, mul_im, inv_re, re_ofNat, normSq_ofNat, div_self_mul_self',
      inv_im, im_ofNat, neg_zero, zero_div, zero_mul, add_zero, Complex.log_im]
    have := Complex.arg_le_pi z
    linarith [Real.pi_pos]

lemma norm_complex_log_le {z : ℂ} (hz : z ≠ 0) :
    ‖Complex.log z‖ ≤ |Real.log ‖z‖| + Real.pi := by
  have h1 : ‖Complex.log z‖ ≤ |(Complex.log z).re| + |(Complex.log z).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  rw [Complex.log_re, Complex.log_im] at h1
  have h2 : |z.arg| ≤ Real.pi := Complex.abs_arg_le_pi z
  linarith

lemma abs_log_le_of_mem_Icc {u x v : ℝ} (hu : 0 < u) (hux : u ≤ x) (hxv : x ≤ v) :
    |Real.log x| ≤ |Real.log u| + |Real.log v| := by
  have h1 : Real.log u ≤ Real.log x := Real.log_le_log hu hux
  have h2 : Real.log x ≤ Real.log v := Real.log_le_log (hu.trans_le hux) hxv
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log u), abs_nonneg (Real.log v)]
  · linarith [le_abs_self (Real.log v), abs_nonneg (Real.log u)]

/-! ### Section 2: Universal integrability and asymptotic helpers -/

lemma integrableOn_Ioi_pow_mul_exp_neg {c : ℝ} (hc : 0 < c) (n : ℕ) :
    IntegrableOn (fun s : ℝ => s ^ n * Real.exp (-c * s)) (Ioi 0) := by
  have h1 : IntegrableOn (fun s : ℝ => Real.exp (-(c / 2) * s)) (Ioi 0) := by
    have := integrableOn_exp_mul_Ioi (a := -(c / 2)) (by linarith) 0
    simpa only [neg_mul] using this
  have hlim : Tendsto (fun s : ℝ => s ^ n * Real.exp (-(c / 2) * s)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun s : ℝ => ((c / 2) * s) ^ n * Real.exp (-((c / 2) * s))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
        (tendsto_id.const_mul_atTop (half_pos hc))
    have h3 : Tendsto (fun s : ℝ => ((c / 2) ^ n)⁻¹ * (((c / 2) * s) ^ n * Real.exp (-((c / 2) * s))))
        atTop (𝓝 0) := by
      simpa using h2.const_mul (((c / 2) ^ n)⁻¹)
    refine h3.congr fun s => ?_
    rw [mul_pow, ← mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero n (half_pos hc).ne'), neg_mul]
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 one_pos))
  have hM' : ∀ s : ℝ, max 0 M ≤ s → s ^ n * Real.exp (-c * s) ≤ Real.exp (-(c / 2) * s) := by
    intro s hs
    have hsM : M ≤ s := (le_max_right 0 M).trans hs
    have hs0 : 0 ≤ s := (le_max_left 0 M).trans hs
    have hb : |s ^ n * Real.exp (-(c / 2) * s)| < 1 := by
      simpa [Real.dist_eq] using hM s hsM
    have hle : s ^ n * Real.exp (-(c / 2) * s) ≤ 1 := (le_abs_self _).trans hb.le
    calc s ^ n * Real.exp (-c * s)
        = (s ^ n * Real.exp (-(c / 2) * s)) * Real.exp (-(c / 2) * s) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 1 * Real.exp (-(c / 2) * s) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = Real.exp (-(c / 2) * s) := one_mul _
  have hsplit : Ioi (0 : ℝ) = Ioc 0 (max 0 M) ∪ Ioi (max 0 M) :=
    (Ioc_union_Ioi_eq_Ioi (le_max_left 0 M)).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · refine (h1.mono_set (Ioi_subset_Ioi (le_max_left 0 M))).mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := (le_max_left 0 M).trans hs.le
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs0 n) (Real.exp_pos _).le)]
    exact hM' s hs.le

lemma abs_log_pow_le_rpow_on_Ioc {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (k : ℕ) :
    |Real.log s| ^ k ≤ ((2 * (k + 1) : ℝ) ^ k) * s ^ (-(1 / 2 : ℝ)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [pow_zero, one_mul]
    have : (1 : ℝ) ≤ s ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hs0.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hs0 _)).mpr (Real.rpow_le_one hs0.le hs1 (by norm_num))
    exact this
  · have hlog_nonpos : Real.log s ≤ 0 := Real.log_nonpos hs0.le hs1
    rw [abs_of_nonpos hlog_nonpos]
    set r : ℝ := 1 / (2 * (k : ℝ))
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hr_pos : 0 < r := by positivity
    have hlog_le : -Real.log s ≤ (2 * (k : ℝ)) * s ^ (-r) := by
      have h1 : Real.log (s ^ (-r)) ≤ s ^ (-r) := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hs0 _)).trans (by linarith)
      rw [Real.log_rpow hs0] at h1
      have h2 : (-r) * Real.log s = r * (-Real.log s) := by ring
      rw [h2] at h1
      have h3 : (2 * (k : ℝ)) * (r * (-Real.log s)) ≤ (2 * (k : ℝ)) * s ^ (-r) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h4 : (2 * (k : ℝ)) * r = 1 := by
        simp only [r]
        field_simp
      rwa [← mul_assoc, h4, one_mul] at h3
    calc (-Real.log s) ^ k
        ≤ ((2 * (k : ℝ)) * s ^ (-r)) ^ k :=
          pow_le_pow_left₀ (neg_nonneg.mpr hlog_nonpos) hlog_le k
      _ = (2 * (k : ℝ)) ^ k * (s ^ (-r)) ^ k := mul_pow _ _ _
      _ = (2 * (k : ℝ)) ^ k * s ^ (-(1 / 2 : ℝ)) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
          congr 1
          simp only [r]
          field_simp
      _ ≤ (2 * ((k : ℝ) + 1)) ^ k * s ^ (-(1 / 2 : ℝ)) := by
          gcongr
          linarith

lemma integrableOn_Ioi_poly_exp_log {c : ℝ} (hc : 0 < c) (p k : ℕ) :
    IntegrableOn (fun s : ℝ => s ^ p * Real.exp (-c * s) * |Real.log s| ^ k) (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hrpow : IntegrableOn (fun s : ℝ => ((2 * (k + 1) : ℝ) ^ k) * s ^ (-(1 / 2 : ℝ))) (Ioc 0 1) := by
      have h0 : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h0
      exact h0.const_mul _
    refine hrpow.mono' ?_ ?_
    · exact ((continuousOn_pow p).mul (Continuous.continuousOn (by fun_prop)) |>.mul
        ((Real.continuousOn_log.mono fun x hx => ne_of_gt hx.1).abs.pow k)).aestronglyMeasurable
        measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 : 0 ≤ s := hs.1.le
      have hsp : s ^ p ≤ 1 := pow_le_one₀ hs0 hs.2
      have hexp : Real.exp (-c * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      rw [Real.norm_of_nonneg (by positivity)]
      calc s ^ p * Real.exp (-c * s) * |Real.log s| ^ k
          ≤ 1 * 1 * |Real.log s| ^ k := by
            gcongr
        _ = |Real.log s| ^ k := by ring
        _ ≤ ((2 * (k + 1) : ℝ) ^ k) * s ^ (-(1 / 2 : ℝ)) :=
            abs_log_pow_le_rpow_on_Ioc hs.1 hs.2 k
  · have hdom : IntegrableOn (fun s : ℝ => s ^ (p + k) * Real.exp (-c * s)) (Ioi 1) :=
      (integrableOn_Ioi_pow_mul_exp_neg hc (p + k)).mono_set (Ioi_subset_Ioi zero_le_one)
    refine hdom.mono' ?_ ?_
    · exact ((continuousOn_pow p).mul (Continuous.continuousOn (by fun_prop)) |>.mul
        ((Real.continuousOn_log.mono fun x hx => ne_of_gt (zero_lt_one.trans hx)).abs.pow k)).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := zero_lt_one.trans hs
      have hlog_nonneg : 0 ≤ Real.log s := Real.log_nonneg hs.le
      have hlog_le : |Real.log s| ≤ s := by
        rw [abs_of_nonneg hlog_nonneg]
        exact (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
      rw [Real.norm_of_nonneg (by positivity)]
      calc s ^ p * Real.exp (-c * s) * |Real.log s| ^ k
          ≤ s ^ p * Real.exp (-c * s) * s ^ k := by gcongr
        _ = s ^ (p + k) * Real.exp (-c * s) := by rw [pow_add]; ring

lemma tendsto_mul_abs_log_pow_nhdsGT_zero (k : ℕ) :
    Tendsto (fun s : ℝ => s * |Real.log s| ^ k) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun s : ℝ => ((2 * (k + 1) : ℝ) ^ k) * s ^ (1 / 2 : ℝ)) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hs0 : 0 ≤ s := hs.1.le
    rw [Real.norm_of_nonneg (by positivity)]
    calc s * |Real.log s| ^ k
        ≤ s * (((2 * (k + 1) : ℝ) ^ k) * s ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (abs_log_pow_le_rpow_on_Ioc hs.1 hs.2.le k) hs.1.le
      _ = ((2 * (k + 1) : ℝ) ^ k) * (s ^ (1 : ℝ) * s ^ (-(1 / 2 : ℝ))) := by
          rw [Real.rpow_one]; ring
      _ = ((2 * (k + 1) : ℝ) ^ k) * s ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hs.1]; norm_num
  · have h1 : Tendsto (fun s : ℝ => s ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h0 := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt (x := (0 : ℝ))).tendsto
      rw [Real.zero_rpow (by norm_num)] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    simpa using h1.const_mul ((2 * (k + 1) : ℝ) ^ k)

lemma tendsto_pow_mul_exp_neg_mul_abs_log_pow_atTop {c : ℝ} (hc : 0 < c) (p k : ℕ) :
    Tendsto (fun s : ℝ => s ^ p * Real.exp (-c * s) * |Real.log s| ^ k) atTop (𝓝 0) := by
  have hlim : Tendsto (fun s : ℝ => s ^ (p + k) * Real.exp (-c * s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => (c * s) ^ (p + k) * Real.exp (-(c * s))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (p + k)).comp
        (tendsto_id.const_mul_atTop hc)
    have h2 : Tendsto (fun s : ℝ => (c ^ (p + k))⁻¹ * ((c * s) ^ (p + k) * Real.exp (-(c * s))))
        atTop (𝓝 0) := by simpa using h1.const_mul ((c ^ (p + k))⁻¹)
    refine h2.congr fun s => ?_
    rw [mul_pow, ← mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ hc.ne'), neg_mul]
  refine squeeze_zero_norm' (a := fun s : ℝ => s ^ (p + k) * Real.exp (-c * s)) ?_ hlim
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hlog_le : |Real.log s| ≤ s := by
    rw [abs_of_nonneg (Real.log_nonneg hs.le)]
    exact (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
  rw [Real.norm_of_nonneg (by positivity)]
  calc s ^ p * Real.exp (-c * s) * |Real.log s| ^ k
      ≤ s ^ p * Real.exp (-c * s) * s ^ k := by gcongr
    _ = s ^ (p + k) * Real.exp (-c * s) := by rw [pow_add]; ring

/-! ### Section 3: Real Gamma derivative and Euler-Mascheroni integrals -/

lemma integral_exp_neg_mul_log_one :
    ∫ x in Ioi (0 : ℝ), Real.exp (-x) * Real.log x = -Real.eulerMascheroniConstant := by
  have h1 : HasDerivAt Complex.GammaIntegral
      (∫ x : ℝ in Ioi (0 : ℝ), (x : ℂ) ^ ((1 : ℂ) - 1) * ((Real.log x : ℂ) * (Real.exp (-x) : ℂ))) 1 :=
    Complex.hasDerivAt_GammaIntegral (by simp)
  have heq : Complex.Gamma =ᶠ[𝓝 (1 : ℂ)] Complex.GammaIntegral := by
    have hopen : IsOpen {s : ℂ | 0 < s.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
    filter_upwards [hopen.mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)] with s hs
    exact Complex.Gamma_eq_integral hs
  have h2 : HasDerivAt Complex.Gamma
      (∫ x : ℝ in Ioi (0 : ℝ), (x : ℂ) ^ ((1 : ℂ) - 1) * ((Real.log x : ℂ) * (Real.exp (-x) : ℂ))) 1 :=
    h1.congr_of_eventuallyEq heq
  have h3 := h2.unique Complex.hasDerivAt_Gamma_one
  have h4 : (∫ x : ℝ in Ioi (0 : ℝ), (x : ℂ) ^ ((1 : ℂ) - 1) * ((Real.log x : ℂ) * (Real.exp (-x) : ℂ)))
      = ((∫ x : ℝ in Ioi (0 : ℝ), Real.exp (-x) * Real.log x : ℝ) : ℂ) := by
    have hof : ((∫ x : ℝ in Ioi (0 : ℝ), Real.exp (-x) * Real.log x : ℝ) : ℂ) =
        ∫ x : ℝ in Ioi (0 : ℝ), ((Real.exp (-x) * Real.log x : ℝ) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ)).symm
    rw [hof]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp [mul_comm]
  rw [h4] at h3
  exact_mod_cast h3

lemma integral_exp_neg_mul {t : ℝ} (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-t * x) = 1 / t := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ => -Real.exp (-t * s) / t) (Real.exp (-t * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ => -t * s) (-t) x := by
      simpa using (hasDerivAt_id x).const_mul (-t)
    have h2 : HasDerivAt (fun s : ℝ => -Real.exp (-t * s) / t)
        (-(Real.exp (-t * x) * (-t)) / t) x :=
      ((h1.exp).fun_neg).div_const t
    convert h2 using 1
    field_simp
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-t * x)) (Ioi 0) := by
    have := integrableOn_exp_mul_Ioi (a := -t) (by linarith) 0
    simpa only [neg_mul] using this
  have hlim : Tendsto (fun s : ℝ => -Real.exp (-t * s) / t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -t * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    have h2 : Tendsto (fun s : ℝ => Real.exp (-t * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using (h2.neg).div_const t
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  simp
  ring

lemma integral_exp_neg_mul_log {t : ℝ} (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-t * x) * Real.log x =
      (-Real.eulerMascheroniConstant - Real.log t) / t := by
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ => Real.exp (-u) * Real.log (t⁻¹ * u)) (0 : ℝ) ht
  simp only [mul_zero, smul_eq_mul] at hsub
  have hrewrite : ∫ x in Ioi (0 : ℝ), Real.exp (-t * x) * Real.log x =
      t⁻¹ * ∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.log (t⁻¹ * u) := by
    rw [← hsub]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp [neg_mul, inv_mul_cancel_left₀ ht.ne']
  rw [hrewrite]
  have hsplit : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.log (t⁻¹ * u) =
      (∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.log u) -
        Real.log t * ∫ u in Ioi (0 : ℝ), Real.exp (-u) := by
    have h1 : IntegrableOn (fun u : ℝ => Real.exp (-u) * Real.log u) (Ioi 0) := by
      have hdom := integrableOn_Ioi_poly_exp_log one_pos 0 1
      refine hdom.mono' ?_ ?_
      · exact ((Continuous.continuousOn (by fun_prop)).mul
          (Real.continuousOn_log.mono fun x hx => ne_of_gt hx)).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
        simp [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h2 : IntegrableOn (fun u : ℝ => Real.log t * Real.exp (-u)) (Ioi 0) := by
      change Integrable _ _
      have := integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
      simpa only [neg_one_mul] using this.const_mul (Real.log t)
    rw [← integral_const_mul, ← integral_sub h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [Real.log_mul (inv_ne_zero ht.ne') (ne_of_gt hu), Real.log_inv]
    ring
  rw [hsplit, integral_exp_neg_mul_log_one]
  have hexp1 : ∫ u in Ioi (0 : ℝ), Real.exp (-u) = 1 := by
    simpa using integral_exp_neg_mul one_pos
  rw [hexp1]
  ring

/-! ### Section 4: Ray rotation from angle pi/4 down to 0+ -/

noncomputable def rotIntegrand (k : ℕ) (t θ s : ℝ) : ℂ :=
  Complex.exp (-(t : ℂ) * (s : ℂ) * Complex.exp ((θ : ℂ) * I))
    * ((Real.log s : ℂ) + ((θ - Real.pi : ℝ) : ℂ) * I) ^ k
    * Complex.exp ((θ : ℂ) * I)

lemma norm_rotIntegrand_le {k : ℕ} {t θ s : ℝ} (ht : 0 < t)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 3) (hs : 0 < s) :
    ‖rotIntegrand k t θ s‖ ≤ Real.exp (-(t / 2) * s) * (|Real.log s| + Real.pi) ^ k := by
  have hcos : 1 / 2 ≤ Real.cos θ := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos]) hθ1
  have hexp : ‖Complex.exp (-(t : ℂ) * (s : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ≤
      Real.exp (-(t / 2) * s) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (-(t : ℂ) * (s : ℂ) * Complex.exp ((θ : ℂ) * I)).re = -t * s * Real.cos θ := by
      simp [Complex.exp_ofReal_mul_I_re]
    rw [hre]
    have hts : 0 < t * s := mul_pos ht hs
    nlinarith
  have hlog : ‖((Real.log s : ℂ) + ((θ - Real.pi : ℝ) : ℂ) * I)‖ ≤ |Real.log s| + Real.pi := by
    have h1 := Complex.norm_le_abs_re_add_abs_im ((Real.log s : ℂ) + ((θ - Real.pi : ℝ) : ℂ) * I)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_mul, zero_add] at h1
    have h2 : |θ - Real.pi| ≤ Real.pi := by
      rw [abs_le]
      constructor <;> linarith [Real.pi_pos]
    linarith
  simp only [rotIntegrand, norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact mul_le_mul hexp (pow_le_pow_left₀ (norm_nonneg _) hlog k) (by positivity) (Real.exp_pos _).le

lemma integrableOn_abs_log_add_pi_pow {c : ℝ} (hc : 0 < c) (p k : ℕ) :
    IntegrableOn (fun s : ℝ => s ^ p * Real.exp (-c * s) * (|Real.log s| + Real.pi) ^ k) (Ioi 0) := by
  have hexpand : ∀ s : ℝ, s ^ p * Real.exp (-c * s) * (|Real.log s| + Real.pi) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * Real.pi ^ (k - j) * (s ^ p * Real.exp (-c * s) * |Real.log s| ^ j) := by
    intro s
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hexpand]
  refine integrable_finset_sum _ fun j _ => ?_
  exact (integrableOn_Ioi_poly_exp_log hc p j).const_mul _

lemma hasDerivAt_rotIntegrand_theta (k : ℕ) (t θ s : ℝ) :
    HasDerivAt (fun θ' : ℝ => rotIntegrand k t θ' s)
      (I * (Complex.exp (-(t : ℂ) * (s : ℂ) * Complex.exp ((θ : ℂ) * I))
        * Complex.exp ((θ : ℂ) * I)
        * ((-(t : ℂ) * (s : ℂ) * Complex.exp ((θ : ℂ) * I) + 1)
            * ((Real.log s : ℂ) + ((θ - Real.pi : ℝ) : ℂ) * I) ^ k
          + (k : ℂ) * ((Real.log s : ℂ) + ((θ - Real.pi : ℝ) : ℂ) * I) ^ (k - 1)))) θ := by
  have he : HasDerivAt (fun θ' : ℝ => Complex.exp ((θ' : ℂ) * I)) (I * Complex.exp ((θ : ℂ) * I)) θ := by
    have h1 : HasDerivAt (fun θ' : ℝ => (θ' : ℂ) * I) I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const I
    simpa [mul_comm] using h1.cexp
  have hexp : HasDerivAt (fun θ' : ℝ => Complex.exp (-(t : ℂ) * (s : ℂ) * Complex.exp ((θ' : ℂ) * I)))
      ((-(t : ℂ) * (s : ℂ) * (I * Complex.exp ((θ : ℂ) * I)))
        * Complex.exp (-(t : ℂ) * (s : ℂ) * Complex.exp ((θ : ℂ) * I))) θ := by
    have h1 := he.const_mul (-(t : ℂ) * (s : ℂ))
    simpa [mul_comm] using h1.cexp
  have hlog : HasDerivAt (fun θ' : ℝ => ((Real.log s : ℂ) + ((θ' - Real.pi : ℝ) : ℂ) * I) ^ k)
      ((k : ℂ) * ((Real.log s : ℂ) + ((θ - Real.pi : ℝ) : ℂ) * I) ^ (k - 1) * I) θ := by
    have h1 : HasDerivAt (fun θ' : ℝ => (Real.log s : ℂ) + ((θ' - Real.pi : ℝ) : ℂ) * I) I θ := by
      have ha : HasDerivAt (fun θ' : ℝ => ((θ' - Real.pi : ℝ) : ℂ)) 1 θ := by
        have := (hasDerivAt_id θ).sub_const Real.pi
        simpa using this.ofReal_comp
      simpa using (ha.mul_const I).const_add (Real.log s : ℂ)
    exact h1.fun_pow k
  have hprod := (hexp.fun_mul hlog).fun_mul he
  refine hprod.congr_deriv ?_
  ring

lemma hasDerivAt_s_mul_rotIntegrand (k : ℕ) (t θ : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s' : ℝ => (s' : ℂ) * rotIntegrand k t θ s')
      (Complex.exp (-(t : ℂ) * (s : ℂ) * Complex.exp ((θ : ℂ) * I))
        * Complex.exp ((θ : ℂ) * I)
        * ((-(t : ℂ) * (s : ℂ) * Complex.exp ((θ : ℂ) * I) + 1)
            * ((Real.log s : ℂ) + ((θ - Real.pi : ℝ) : ℂ) * I) ^ k
          + (k : ℂ) * ((Real.log s : ℂ) + ((θ - Real.pi : ℝ) : ℂ) * I) ^ (k - 1))) s := by
  have hs' : HasDerivAt (fun s' : ℝ => (s' : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
  have hexp : HasDerivAt (fun s' : ℝ => Complex.exp (-(t : ℂ) * (s' : ℂ) * Complex.exp ((θ : ℂ) * I)))
      ((-(t : ℂ) * Complex.exp ((θ : ℂ) * I))
        * Complex.exp (-(t : ℂ) * (s : ℂ) * Complex.exp ((θ : ℂ) * I))) s := by
    have h1 : HasDerivAt (fun s' : ℝ => -(t : ℂ) * (s' : ℂ) * Complex.exp ((θ : ℂ) * I))
        (-(t : ℂ) * 1 * Complex.exp ((θ : ℂ) * I)) s :=
      (hs'.const_mul (-(t : ℂ))).mul_const (Complex.exp ((θ : ℂ) * I))
    simpa [mul_comm] using h1.cexp
  have hlog : HasDerivAt (fun s' : ℝ => ((Real.log s' : ℂ) + ((θ - Real.pi : ℝ) : ℂ) * I) ^ k)
      ((k : ℂ) * ((Real.log s : ℂ) + ((θ - Real.pi : ℝ) : ℂ) * I) ^ (k - 1) * (s : ℂ)⁻¹) s := by
    have h1 : HasDerivAt (fun s' : ℝ => (Real.log s' : ℂ) + ((θ - Real.pi : ℝ) : ℂ) * I) (s : ℂ)⁻¹ s := by
      have ha : HasDerivAt (fun s' : ℝ => (Real.log s' : ℂ)) (s : ℂ)⁻¹ s := by
        simpa using (Real.hasDerivAt_log hs.ne').ofReal_comp
      exact ha.add_const _
    exact h1.fun_pow k
  have hprod := ((hs'.fun_mul hexp).fun_mul hlog).mul_const (Complex.exp ((θ : ℂ) * I))
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun s' => by
    simp only [rotIntegrand]; ring)).congr_deriv ?_
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  field_simp [hs_ne]
  ring

lemma hasDerivAt_rotIntegral_zero (k : ℕ) {t θ : ℝ} (ht : 0 < t)
    (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 3)) :
    HasDerivAt (fun θ' : ℝ => ∫ s in Ioi (0 : ℝ), rotIntegrand k t θ' s) 0 θ := by
  let F' : ℝ → ℝ → ℂ := fun θ' s =>
    I * (Complex.exp (-(t : ℂ) * (s : ℂ) * Complex.exp ((θ' : ℂ) * I))
      * Complex.exp ((θ' : ℂ) * I)
      * ((-(t : ℂ) * (s : ℂ) * Complex.exp ((θ' : ℂ) * I) + 1)
          * ((Real.log s : ℂ) + ((θ' - Real.pi : ℝ) : ℂ) * I) ^ k
        + (k : ℂ) * ((Real.log s : ℂ) + ((θ' - Real.pi : ℝ) : ℂ) * I) ^ (k - 1)))
  let bound : ℝ → ℝ := fun s =>
    Real.exp (-(t / 2) * s) * ((t * s + 1) * (|Real.log s| + Real.pi) ^ k
      + (k : ℝ) * (|Real.log s| + Real.pi) ^ (k - 1))
  have hbound_int : IntegrableOn bound (Ioi 0) := by
    have h1 := (integrableOn_abs_log_add_pi_pow (half_pos ht) 1 k).const_mul t
    have h2 := integrableOn_abs_log_add_pi_pow (half_pos ht) 0 k
    have h3 := (integrableOn_abs_log_add_pi_pow (half_pos ht) 0 (k - 1)).const_mul (k : ℝ)
    refine ((h1.add h2).add h3).congr (Eventually.of_forall fun s => ?_)
    simp only [bound, pow_one, pow_zero, one_mul, Pi.add_apply]
    ring
  have hmeas : ∀ θ' : ℝ, AEStronglyMeasurable (rotIntegrand k t θ') (volume.restrict (Ioi 0)) := by
    intro θ'
    have hc : ContinuousOn (rotIntegrand k t θ') (Ioi 0) := by
      refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) continuousOn_const
      · exact Continuous.continuousOn (by fun_prop)
      · exact ((ContinuousOn.comp continuous_ofReal.continuousOn
          (Real.continuousOn_log.mono fun x hx => ne_of_gt hx) (mapsTo_univ _ _)).add
          continuousOn_const).pow k
    exact hc.aestronglyMeasurable measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' θ) (volume.restrict (Ioi 0)) := by
    have hc : ContinuousOn (F' θ) (Ioi 0) := by
      refine continuousOn_const.mul (ContinuousOn.mul
        (ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) continuousOn_const) ?_)
      have hlogc : ContinuousOn (fun s : ℝ => (Real.log s : ℂ) + ((θ - Real.pi : ℝ) : ℂ) * I) (Ioi 0) :=
        (ContinuousOn.comp continuous_ofReal.continuousOn
          (Real.continuousOn_log.mono fun x hx => ne_of_gt hx) (mapsTo_univ _ _)).add
          continuousOn_const
      exact ((Continuous.continuousOn (by fun_prop)).mul (hlogc.pow k)).add
        (continuousOn_const.mul (hlogc.pow (k - 1)))
    exact hc.aestronglyMeasurable measurableSet_Ioi
  have hF_int : IntegrableOn (rotIntegrand k t θ) (Ioi 0) := by
    refine (integrableOn_abs_log_add_pi_pow (half_pos ht) 0 k).mono' (hmeas θ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simpa only [pow_zero, one_mul] using norm_rotIntegrand_le ht hθ.1.le hθ.2.le hs
  have hle : ∀ᵐ s ∂(volume.restrict (Ioi 0)), ∀ θ' ∈ Ioo (0 : ℝ) (Real.pi / 3),
      ‖F' θ' s‖ ≤ bound s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs θ' hθ'
    have hs0 : 0 < s := hs
    have hcos : 1 / 2 ≤ Real.cos θ' := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hθ'.1.le (by linarith [Real.pi_pos]) hθ'.2.le
    have hexp : ‖Complex.exp (-(t : ℂ) * (s : ℂ) * Complex.exp ((θ' : ℂ) * I))‖ ≤
        Real.exp (-(t / 2) * s) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : (-(t : ℂ) * (s : ℂ) * Complex.exp ((θ' : ℂ) * I)).re = -t * s * Real.cos θ' := by
        simp [Complex.exp_ofReal_mul_I_re]
      rw [hre]
      have hts : 0 < t * s := mul_pos ht hs0
      nlinarith
    have hlog : ‖((Real.log s : ℂ) + ((θ' - Real.pi : ℝ) : ℂ) * I)‖ ≤ |Real.log s| + Real.pi := by
      have h1 := Complex.norm_le_abs_re_add_abs_im ((Real.log s : ℂ) + ((θ' - Real.pi : ℝ) : ℂ) * I)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_mul, zero_add] at h1
      have h2 : |θ' - Real.pi| ≤ Real.pi := by
        rw [abs_le]
        constructor <;> linarith [Real.pi_pos, hθ'.1, hθ'.2]
      linarith
    have hfac : ‖-(t : ℂ) * (s : ℂ) * Complex.exp ((θ' : ℂ) * I) + 1‖ ≤ t * s + 1 := by
      calc ‖-(t : ℂ) * (s : ℂ) * Complex.exp ((θ' : ℂ) * I) + 1‖
          ≤ ‖-(t : ℂ) * (s : ℂ) * Complex.exp ((θ' : ℂ) * I)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = t * s + 1 := by
            simp [abs_of_pos ht, abs_of_pos hs0, Complex.norm_exp_ofReal_mul_I]
    simp only [F', norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    refine mul_le_mul hexp ?_ (norm_nonneg _) (Real.exp_pos _).le
    calc ‖(-(t : ℂ) * (s : ℂ) * Complex.exp ((θ' : ℂ) * I) + 1)
            * ((Real.log s : ℂ) + ((θ' - Real.pi : ℝ) : ℂ) * I) ^ k
          + (k : ℂ) * ((Real.log s : ℂ) + ((θ' - Real.pi : ℝ) : ℂ) * I) ^ (k - 1)‖
        ≤ ‖(-(t : ℂ) * (s : ℂ) * Complex.exp ((θ' : ℂ) * I) + 1)
            * ((Real.log s : ℂ) + ((θ' - Real.pi : ℝ) : ℂ) * I) ^ k‖
          + ‖(k : ℂ) * ((Real.log s : ℂ) + ((θ' - Real.pi : ℝ) : ℂ) * I) ^ (k - 1)‖ := norm_add_le _ _
      _ ≤ (t * s + 1) * (|Real.log s| + Real.pi) ^ k + (k : ℝ) * (|Real.log s| + Real.pi) ^ (k - 1) := by
          rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
          gcongr
  have hdiff : ∀ᵐ s ∂(volume.restrict (Ioi 0)), ∀ θ' ∈ Ioo (0 : ℝ) (Real.pi / 3),
      HasDerivAt (fun θ'' => rotIntegrand k t θ'' s) (F' θ' s) θ' :=
    Eventually.of_forall fun s θ' _ => hasDerivAt_rotIntegrand_theta k t θ' s
  have hleib := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioo.mem_nhds hθ) (Eventually.of_forall hmeas) hF_int hF'_meas hle hbound_int hdiff
  refine hleib.2.congr_deriv ?_
  have hint_s : IntegrableOn (fun s : ℝ =>
      Complex.exp (-(t : ℂ) * (s : ℂ) * Complex.exp ((θ : ℂ) * I))
        * Complex.exp ((θ : ℂ) * I)
        * ((-(t : ℂ) * (s : ℂ) * Complex.exp ((θ : ℂ) * I) + 1)
            * ((Real.log s : ℂ) + ((θ - Real.pi : ℝ) : ℂ) * I) ^ k
          + (k : ℂ) * ((Real.log s : ℂ) + ((θ - Real.pi : ℝ) : ℂ) * I) ^ (k - 1))) (Ioi 0) := by
    have h1 := hleib.1.const_mul (-I)
    refine h1.congr (Eventually.of_forall fun s => ?_)
    simp [F', ← mul_assoc]
  have hcont0 : ContinuousWithinAt (fun s : ℝ => (s : ℂ) * rotIntegrand k t θ s) (Ici 0) 0 := by
    have hici : Ici (0 : ℝ) = insert 0 (Ioi 0) := by
      ext x; simp [le_iff_eq_or_lt, eq_comm]
    rw [ContinuousWithinAt, hici, nhdsWithin_insert, tendsto_sup]
    have hval : ((0 : ℝ) : ℂ) * rotIntegrand k t θ 0 = 0 := by simp
    rw [hval]
    refine ⟨by simpa only [ofReal_zero, zero_mul] using
      tendsto_pure_nhds (fun s : ℝ => (s : ℂ) * rotIntegrand k t θ s) 0, ?_⟩
    refine squeeze_zero_norm' (a := fun s : ℝ => s * (|Real.log s| + Real.pi) ^ k) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : 0 < s := hs
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      have h1 := norm_rotIntegrand_le (k := k) ht hθ.1.le hθ.2.le hs0
      have hexp : Real.exp (-(t / 2) * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc s * ‖rotIntegrand k t θ s‖
          ≤ s * (Real.exp (-(t / 2) * s) * (|Real.log s| + Real.pi) ^ k) :=
            mul_le_mul_of_nonneg_left h1 hs0.le
        _ ≤ s * (1 * (|Real.log s| + Real.pi) ^ k) := by gcongr
        _ = s * (|Real.log s| + Real.pi) ^ k := by ring
    · have hexp : ∀ s : ℝ, s * (|Real.log s| + Real.pi) ^ k =
          ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * Real.pi ^ (k - j) * (s * |Real.log s| ^ j) := by
        intro s
        rw [add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      simp_rw [hexp]
      simpa using tendsto_finset_sum (Finset.range (k + 1)) fun j _ =>
        (tendsto_mul_abs_log_pow_nhdsGT_zero j).const_mul ((k.choose j : ℝ) * Real.pi ^ (k - j))
  have hlimTop : Tendsto (fun s : ℝ => (s : ℂ) * rotIntegrand k t θ s) atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun s : ℝ => s * Real.exp (-(t / 2) * s) * (|Real.log s| + Real.pi) ^ k) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
      calc s * ‖rotIntegrand k t θ s‖
          ≤ s * (Real.exp (-(t / 2) * s) * (|Real.log s| + Real.pi) ^ k) :=
            mul_le_mul_of_nonneg_left (norm_rotIntegrand_le ht hθ.1.le hθ.2.le hs) hs.le
        _ = s * Real.exp (-(t / 2) * s) * (|Real.log s| + Real.pi) ^ k := by ring
    · have hexp : ∀ s : ℝ, s * Real.exp (-(t / 2) * s) * (|Real.log s| + Real.pi) ^ k =
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * Real.pi ^ (k - j) * (s ^ 1 * Real.exp (-(t / 2) * s) * |Real.log s| ^ j) := by
        intro s
        rw [add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      simp_rw [hexp]
      simpa using tendsto_finset_sum (Finset.range (k + 1)) fun j _ =>
        (tendsto_pow_mul_exp_neg_mul_abs_log_pow_atTop (half_pos ht) 1 j).const_mul
          ((k.choose j : ℝ) * Real.pi ^ (k - j))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont0
    (fun s hs => hasDerivAt_s_mul_rotIntegrand k t θ hs) hint_s hlimTop
  have hzero : ((0 : ℝ) : ℂ) * rotIntegrand k t θ 0 = 0 := by simp
  rw [hzero, sub_zero] at hftc
  have hpull : ∫ s in Ioi (0 : ℝ), F' θ s = I * ∫ s in Ioi (0 : ℝ),
      (Complex.exp (-(t : ℂ) * (s : ℂ) * Complex.exp ((θ : ℂ) * I))
        * Complex.exp ((θ : ℂ) * I)
        * ((-(t : ℂ) * (s : ℂ) * Complex.exp ((θ : ℂ) * I) + 1)
            * ((Real.log s : ℂ) + ((θ - Real.pi : ℝ) : ℂ) * I) ^ k
          + (k : ℂ) * ((Real.log s : ℂ) + ((θ - Real.pi : ℝ) : ℂ) * I) ^ (k - 1))) :=
    integral_const_mul I _
  rw [hpull, hftc, mul_zero]

lemma rotIntegral_pi_div_four (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ s in Ioi (0 : ℝ), rotIntegrand k t (Real.pi / 4) s =
      ∫ s in Ioi (0 : ℝ), Complex.exp (-(t : ℂ) * (s : ℂ)) * ((Real.log s : ℂ) - (Real.pi : ℂ) * I) ^ k := by
  have hconst : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 3),
      (∫ s in Ioi (0 : ℝ), rotIntegrand k t θ s) =
        ∫ s in Ioi (0 : ℝ), rotIntegrand k t (Real.pi / 4) s := by
    intro θ hθ
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (hasDerivAt_rotIntegral_zero k ht hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hasDerivAt_rotIntegral_zero k ht hx).deriv)
      hθ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have htend : Tendsto (fun θ : ℝ => ∫ s in Ioi (0 : ℝ), rotIntegrand k t θ s) (𝓝[>] 0)
      (𝓝 (∫ s in Ioi (0 : ℝ), Complex.exp (-(t : ℂ) * (s : ℂ)) * ((Real.log s : ℂ) - (Real.pi : ℂ) * I) ^ k)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s : ℝ => Real.exp (-(t / 2) * s) * (|Real.log s| + Real.pi) ^ k) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun θ => ?_
      have hc : ContinuousOn (rotIntegrand k t θ) (Ioi 0) := by
        refine ContinuousOn.mul (ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) ?_) continuousOn_const
        exact ((ContinuousOn.comp continuous_ofReal.continuousOn
          (Real.continuousOn_log.mono fun x hx => ne_of_gt hx) (mapsTo_univ _ _)).add
          continuousOn_const).pow k
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 3 by positivity)] with θ hθ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact norm_rotIntegrand_le ht hθ.1.le hθ.2.le hs
    · exact (integrableOn_abs_log_add_pi_pow (half_pos ht) 0 k).congr_fun
        (fun s _ => by simp) measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      have hc : Continuous (fun θ : ℝ => rotIntegrand k t θ s) := by
        unfold rotIntegrand
        fun_prop
      have h0 : rotIntegrand k t 0 s =
          Complex.exp (-(t : ℂ) * (s : ℂ)) * ((Real.log s : ℂ) - (Real.pi : ℂ) * I) ^ k := by
        simp [rotIntegrand, sub_eq_add_neg]
      rw [← h0]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htend2 : Tendsto (fun θ : ℝ => ∫ s in Ioi (0 : ℝ), rotIntegrand k t θ s) (𝓝[>] 0)
      (𝓝 (∫ s in Ioi (0 : ℝ), rotIntegrand k t (Real.pi / 4) s)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 3 by positivity)] with θ hθ
    exact (hconst θ hθ).symm
  exact tendsto_nhds_unique htend2 htend

lemma log_neg_mul_dirUp {s : ℝ} (hs : 0 < s) :
    Complex.log (-((s : ℂ) * dirUp)) = (Real.log s : ℂ) + ((Real.pi / 4 - Real.pi : ℝ) : ℂ) * I := by
  have heq : -((s : ℂ) * dirUp) = Complex.exp ((Real.log s : ℂ) + ((Real.pi / 4 - Real.pi : ℝ) : ℂ) * I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hs, dirUp_eq]
    have h1 : ((Real.pi / 4 - Real.pi : ℝ) : ℂ) * I = (Real.pi / 4 : ℝ) * I + -(Real.pi * I) := by
      push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  rw [heq]
  apply Complex.log_exp
  · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
    linarith [Real.pi_pos]
  · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
    linarith [Real.pi_pos]

/-! ### Section 5: Apex shift from a = 1 down to a -> 0+ -/

noncomputable def apexIntegrand (k : ℕ) (t a s : ℝ) : ℂ :=
  Complex.exp (-(t : ℂ) * (-(a : ℂ) + (s : ℂ) * dirUp))
    * (Complex.log ((a : ℂ) - (s : ℂ) * dirUp)) ^ k * dirUp

lemma hasDerivAt_apex_a (k : ℕ) (t : ℝ) {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    HasDerivAt (fun a' : ℝ => apexIntegrand k t a' s)
      (Complex.exp (-(t : ℂ) * (-(a : ℂ) + (s : ℂ) * dirUp)) * dirUp
        * ((t : ℂ) * (Complex.log ((a : ℂ) - (s : ℂ) * dirUp)) ^ k
          + (k : ℂ) * (Complex.log ((a : ℂ) - (s : ℂ) * dirUp)) ^ (k - 1)
            * ((a : ℂ) - (s : ℂ) * dirUp)⁻¹)) a := by
  have ha' : HasDerivAt (fun a' : ℝ => (a' : ℂ)) 1 a := Complex.ofRealCLM.hasDerivAt
  have hexp : HasDerivAt (fun a' : ℝ => Complex.exp (-(t : ℂ) * (-(a' : ℂ) + (s : ℂ) * dirUp)))
      ((t : ℂ) * Complex.exp (-(t : ℂ) * (-(a : ℂ) + (s : ℂ) * dirUp))) a := by
    have h1 : HasDerivAt (fun a' : ℝ => -(t : ℂ) * (-(a' : ℂ) + (s : ℂ) * dirUp)) (t : ℂ) a := by
      have := ((ha'.neg).add_const ((s : ℂ) * dirUp)).const_mul (-(t : ℂ))
      simpa using this
    simpa [mul_comm] using h1.cexp
  have hlog : HasDerivAt (fun a' : ℝ => (Complex.log ((a' : ℂ) - (s : ℂ) * dirUp)) ^ k)
      ((k : ℂ) * (Complex.log ((a : ℂ) - (s : ℂ) * dirUp)) ^ (k - 1)
        * ((a : ℂ) - (s : ℂ) * dirUp)⁻¹) a := by
    have h1 : HasDerivAt (fun a' : ℝ => Complex.log ((a' : ℂ) - (s : ℂ) * dirUp))
        (((a : ℂ) - (s : ℂ) * dirUp)⁻¹) a := by
      have := (ha'.sub_const ((s : ℂ) * dirUp)).clog_real (ray_neg_mem_slitPlane ha hs)
      simpa using this
    exact h1.fun_pow k
  refine ((hexp.mul hlog).mul_const dirUp).congr_deriv ?_
  ring

lemma hasDerivAt_apex_s (k : ℕ) (t : ℝ) {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    HasDerivAt (fun s' : ℝ =>
        Complex.exp (-(t : ℂ) * (-(a : ℂ) + (s' : ℂ) * dirUp))
          * (Complex.log ((a : ℂ) - (s' : ℂ) * dirUp)) ^ k)
      (-(Complex.exp (-(t : ℂ) * (-(a : ℂ) + (s : ℂ) * dirUp)) * dirUp
        * ((t : ℂ) * (Complex.log ((a : ℂ) - (s : ℂ) * dirUp)) ^ k
          + (k : ℂ) * (Complex.log ((a : ℂ) - (s : ℂ) * dirUp)) ^ (k - 1)
            * ((a : ℂ) - (s : ℂ) * dirUp)⁻¹))) s := by
  have hs' : HasDerivAt (fun s' : ℝ => (s' : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
  have hexp : HasDerivAt (fun s' : ℝ => Complex.exp (-(t : ℂ) * (-(a : ℂ) + (s' : ℂ) * dirUp)))
      ((-(t : ℂ) * dirUp) * Complex.exp (-(t : ℂ) * (-(a : ℂ) + (s : ℂ) * dirUp))) s := by
    have h1 : HasDerivAt (fun s' : ℝ => -(t : ℂ) * (-(a : ℂ) + (s' : ℂ) * dirUp))
        (-(t : ℂ) * dirUp) s := by
      have := ((hs'.mul_const dirUp).const_add (-(a : ℂ))).const_mul (-(t : ℂ))
      simpa using this
    simpa [mul_comm] using h1.cexp
  have hlog : HasDerivAt (fun s' : ℝ => (Complex.log ((a : ℂ) - (s' : ℂ) * dirUp)) ^ k)
      ((k : ℂ) * (Complex.log ((a : ℂ) - (s : ℂ) * dirUp)) ^ (k - 1)
        * (-dirUp / ((a : ℂ) - (s : ℂ) * dirUp))) s := by
    have h1 : HasDerivAt (fun s' : ℝ => Complex.log ((a : ℂ) - (s' : ℂ) * dirUp))
        (-dirUp / ((a : ℂ) - (s : ℂ) * dirUp)) s := by
      have := ((hs'.mul_const dirUp).const_sub (a : ℂ)).clog_real (ray_neg_mem_slitPlane ha hs)
      simpa using this
    exact h1.fun_pow k
  refine (hexp.mul hlog).congr_deriv ?_
  rw [div_eq_mul_inv]
  ring

lemma norm_log_ray_le_of_pos {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    ‖Complex.log ((a : ℂ) - (s : ℂ) * dirUp)‖ ≤
      |Real.log (a / Real.sqrt 2)| + |Real.log (a + s)| + Real.pi := by
  have hlo : a / Real.sqrt 2 ≤ ‖(a : ℂ) - (s : ℂ) * dirUp‖ := norm_sub_mul_dirUp_ge ha.le s
  have hlo_pos : 0 < a / Real.sqrt 2 := div_pos ha (Real.sqrt_pos.mpr zero_lt_two)
  have hne : (a : ℂ) - (s : ℂ) * dirUp ≠ 0 := by
    intro h
    rw [h, norm_zero] at hlo
    linarith
  have hhi : ‖(a : ℂ) - (s : ℂ) * dirUp‖ ≤ a + s := by
    calc ‖(a : ℂ) - (s : ℂ) * dirUp‖
        ≤ ‖(a : ℂ)‖ + ‖(s : ℂ) * dirUp‖ := norm_sub_le _ _
      _ = a + s := by simp [abs_of_pos ha, abs_of_nonneg hs, norm_dirUp]
  have h1 := norm_complex_log_le hne
  have h2 := abs_log_le_of_mem_Icc hlo_pos hlo hhi
  linarith

lemma abs_log_add_le (M s : ℝ) (hM : 1 ≤ M) (hs : 0 ≤ s) :
    |Real.log (M + s)| ≤ M + s := by
  have hpos : 0 < M + s := by linarith
  rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
  exact (Real.log_le_sub_one_of_pos hpos).trans (by linarith)

lemma integrableOn_Ioi_poly_add_exp {c : ℝ} (hc : 0 < c) (C : ℝ) (k : ℕ) :
    IntegrableOn (fun s : ℝ => Real.exp (-c * s) * (C + s) ^ k) (Ioi 0) := by
  have hexp : ∀ s : ℝ, Real.exp (-c * s) * (C + s) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * C ^ (k - j) * (s ^ j * Real.exp (-c * s)) := by
    intro s
    rw [add_comm C s, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hexp]
  refine integrable_finset_sum _ fun j _ => ?_
  exact (integrableOn_Ioi_pow_mul_exp_neg hc j).const_mul _

lemma hasDerivAt_apexIntegral (k : ℕ) {t a₀ : ℝ} (ht : 0 < t) (ha₀ : 0 < a₀) :
    HasDerivAt (fun a : ℝ => ∫ s in Ioi (0 : ℝ), apexIntegrand k t a s)
      (Complex.exp ((t : ℂ) * (a₀ : ℂ)) * (Complex.log (a₀ : ℂ)) ^ k) a₀ := by
  let U : Set ℝ := Ioo (a₀ / 2) (2 * a₀)
  have hU_mem : U ∈ 𝓝 a₀ := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  let F' : ℝ → ℝ → ℂ := fun a s =>
    Complex.exp (-(t : ℂ) * (-(a : ℂ) + (s : ℂ) * dirUp)) * dirUp
      * ((t : ℂ) * (Complex.log ((a : ℂ) - (s : ℂ) * dirUp)) ^ k
        + (k : ℂ) * (Complex.log ((a : ℂ) - (s : ℂ) * dirUp)) ^ (k - 1)
          * ((a : ℂ) - (s : ℂ) * dirUp)⁻¹)
  set M : ℝ := max 1 (2 * a₀)
  set C : ℝ := |Real.log (a₀ / 2 / Real.sqrt 2)| + Real.pi + M
  have hC_nonneg : 0 ≤ C := by positivity
  let bound : ℝ → ℝ := fun s =>
    Real.exp (t * (2 * a₀)) * Real.exp (-(t * dirUp.re) * s)
      * (t * (C + s) ^ k + (k : ℝ) * (C + s) ^ (k - 1) * (a₀ / 2 / Real.sqrt 2)⁻¹)
  have htr : 0 < t * dirUp.re := mul_pos ht dirUp_re_pos
  have hbound_int : IntegrableOn bound (Ioi 0) := by
    have h1 := (integrableOn_Ioi_poly_add_exp htr C k).const_mul (Real.exp (t * (2 * a₀)) * t)
    have h2 := (integrableOn_Ioi_poly_add_exp htr C (k - 1)).const_mul
      (Real.exp (t * (2 * a₀)) * ((k : ℝ) * (a₀ / 2 / Real.sqrt 2)⁻¹))
    refine (h1.add h2).congr (Eventually.of_forall fun s => ?_)
    simp only [bound, Pi.add_apply]
    ring
  have hmeas : ∀ a ∈ U, AEStronglyMeasurable (apexIntegrand k t a) (volume.restrict (Ioi 0)) := by
    intro a ha
    have ha_pos : 0 < a := (half_pos ha₀).trans ha.1
    have hc : ContinuousOn (apexIntegrand k t a) (Ioi 0) := by
      refine ContinuousOn.mul (ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) ?_) continuousOn_const
      refine ContinuousOn.pow (fun s hs => ?_) k
      exact ((Complex.hasDerivAt_log (ray_neg_mem_slitPlane ha_pos hs.le)).continuousAt).comp
        (f := fun s' : ℝ => (a : ℂ) - (s' : ℂ) * dirUp) (by fun_prop) |>.continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioi
  have hF_int : IntegrableOn (apexIntegrand k t a₀) (Ioi 0) := by
    refine ((integrableOn_Ioi_poly_add_exp htr C k).const_mul (Real.exp (t * (2 * a₀)))).mono'
      (hmeas a₀ ⟨by linarith, by linarith⟩) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hlog : ‖Complex.log ((a₀ : ℂ) - (s : ℂ) * dirUp)‖ ≤ C + s := by
      have h1 := norm_log_ray_le_of_pos ha₀ hs.le
      have hlo : a₀ / 2 / Real.sqrt 2 ≤ ‖(a₀ : ℂ) - (s : ℂ) * dirUp‖ :=
        (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg 2)).trans
          (norm_sub_mul_dirUp_ge ha₀.le s)
      have hhi : ‖(a₀ : ℂ) - (s : ℂ) * dirUp‖ ≤ M + s := by
        have hs0 : 0 < s := hs
        calc ‖(a₀ : ℂ) - (s : ℂ) * dirUp‖
            ≤ ‖(a₀ : ℂ)‖ + ‖(s : ℂ) * dirUp‖ := norm_sub_le _ _
          _ = a₀ + s := by simp [abs_of_pos ha₀, abs_of_pos hs0, norm_dirUp]
          _ ≤ M + s := by linarith [le_max_right (1 : ℝ) (2 * a₀)]
      have hne : (a₀ : ℂ) - (s : ℂ) * dirUp ≠ 0 := by
        intro h
        rw [h, norm_zero] at hlo
        have hpos : 0 < a₀ / 2 / Real.sqrt 2 := by positivity
        linarith
      have h2 := norm_complex_log_le hne
      have h3 := abs_log_le_of_mem_Icc (by positivity) hlo hhi
      have h4 := abs_log_add_le M s (le_max_left 1 (2 * a₀)) hs.le
      simp only [C]
      linarith
    have hexp : ‖Complex.exp (-(t : ℂ) * (-(a₀ : ℂ) + (s : ℂ) * dirUp))‖ ≤
        Real.exp (t * (2 * a₀)) * Real.exp (-(t * dirUp.re) * s) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hre : (-(t : ℂ) * (-(a₀ : ℂ) + (s : ℂ) * dirUp)).re = t * a₀ - t * s * dirUp.re := by
        simp; ring
      rw [hre]
      nlinarith
    simp only [apexIntegrand, norm_mul, norm_pow, norm_dirUp, mul_one]
    calc ‖Complex.exp (-(t : ℂ) * (-(a₀ : ℂ) + (s : ℂ) * dirUp))‖
          * ‖Complex.log ((a₀ : ℂ) - (s : ℂ) * dirUp)‖ ^ k
        ≤ (Real.exp (t * (2 * a₀)) * Real.exp (-(t * dirUp.re) * s)) * (C + s) ^ k :=
          mul_le_mul hexp (pow_le_pow_left₀ (norm_nonneg _) hlog k) (by positivity) (by positivity)
      _ = Real.exp (t * (2 * a₀)) * (Real.exp (-(t * dirUp.re) * s) * (C + s) ^ k) := by ring
  have hF'_meas : AEStronglyMeasurable (F' a₀) (volume.restrict (Ioi 0)) := by
    have hc : ContinuousOn (F' a₀) (Ioi 0) := by
      have hlogc : ContinuousOn (fun s : ℝ => Complex.log ((a₀ : ℂ) - (s : ℂ) * dirUp)) (Ioi 0) :=
        fun s hs => ((Complex.hasDerivAt_log (ray_neg_mem_slitPlane ha₀ hs.le)).continuousAt).comp
          (f := fun s' : ℝ => (a₀ : ℂ) - (s' : ℂ) * dirUp) (by fun_prop) |>.continuousWithinAt
      have hinvc : ContinuousOn (fun s : ℝ => ((a₀ : ℂ) - (s : ℂ) * dirUp)⁻¹) (Ioi 0) := by
        refine ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun s hs => ?_
        exact Complex.slitPlane_ne_zero (ray_neg_mem_slitPlane ha₀ hs.le)
      exact (ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) continuousOn_const).mul
        ((continuousOn_const.mul (hlogc.pow k)).add
          ((continuousOn_const.mul (hlogc.pow (k - 1))).mul hinvc))
    exact hc.aestronglyMeasurable measurableSet_Ioi
  have hle : ∀ᵐ s ∂(volume.restrict (Ioi 0)), ∀ a ∈ U, ‖F' a s‖ ≤ bound s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs a ha
    have ha_pos : 0 < a := (half_pos ha₀).trans ha.1
    have hlo : a₀ / 2 / Real.sqrt 2 ≤ ‖(a : ℂ) - (s : ℂ) * dirUp‖ :=
      (div_le_div_of_nonneg_right ha.1.le (Real.sqrt_nonneg 2)).trans
        (norm_sub_mul_dirUp_ge ha_pos.le s)
    have hlo_pos : 0 < a₀ / 2 / Real.sqrt 2 := by positivity
    have hne : (a : ℂ) - (s : ℂ) * dirUp ≠ 0 := by
      intro h; rw [h, norm_zero] at hlo; linarith
    have hhi : ‖(a : ℂ) - (s : ℂ) * dirUp‖ ≤ M + s := by
      have hs0 : 0 < s := hs
      calc ‖(a : ℂ) - (s : ℂ) * dirUp‖
          ≤ ‖(a : ℂ)‖ + ‖(s : ℂ) * dirUp‖ := norm_sub_le _ _
        _ = a + s := by simp [abs_of_pos ha_pos, abs_of_pos hs0, norm_dirUp]
        _ ≤ M + s := by linarith [ha.2, le_max_right (1 : ℝ) (2 * a₀)]
    have hlog : ‖Complex.log ((a : ℂ) - (s : ℂ) * dirUp)‖ ≤ C + s := by
      have h2 := norm_complex_log_le hne
      have h3 := abs_log_le_of_mem_Icc hlo_pos hlo hhi
      have h4 := abs_log_add_le M s (le_max_left 1 (2 * a₀)) hs.le
      simp only [C]
      linarith
    have hinv : ‖((a : ℂ) - (s : ℂ) * dirUp)⁻¹‖ ≤ (a₀ / 2 / Real.sqrt 2)⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ hlo_pos hlo
    have hexp : ‖Complex.exp (-(t : ℂ) * (-(a : ℂ) + (s : ℂ) * dirUp))‖ ≤
        Real.exp (t * (2 * a₀)) * Real.exp (-(t * dirUp.re) * s) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hre : (-(t : ℂ) * (-(a : ℂ) + (s : ℂ) * dirUp)).re = t * a - t * s * dirUp.re := by
        simp; ring
      rw [hre]
      nlinarith [ha.2]
    simp only [F', bound, norm_mul, norm_dirUp, mul_one]
    refine mul_le_mul hexp ?_ (norm_nonneg _) (by positivity)
    calc ‖(t : ℂ) * (Complex.log ((a : ℂ) - (s : ℂ) * dirUp)) ^ k
          + (k : ℂ) * (Complex.log ((a : ℂ) - (s : ℂ) * dirUp)) ^ (k - 1)
            * ((a : ℂ) - (s : ℂ) * dirUp)⁻¹‖
        ≤ ‖(t : ℂ) * (Complex.log ((a : ℂ) - (s : ℂ) * dirUp)) ^ k‖
          + ‖(k : ℂ) * (Complex.log ((a : ℂ) - (s : ℂ) * dirUp)) ^ (k - 1)
            * ((a : ℂ) - (s : ℂ) * dirUp)⁻¹‖ := norm_add_le _ _
      _ ≤ t * (C + s) ^ k + (k : ℝ) * (C + s) ^ (k - 1) * (a₀ / 2 / Real.sqrt 2)⁻¹ := by
          rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg ht.le, Complex.norm_natCast]
          have hs0 : 0 ≤ s := hs.out.le
          gcongr
  have hdiff : ∀ᵐ s ∂(volume.restrict (Ioi 0)), ∀ a ∈ U,
      HasDerivAt (fun a' => apexIntegrand k t a' s) (F' a s) a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs a ha
    exact hasDerivAt_apex_a k t ((half_pos ha₀).trans ha.1) hs.le
  have hleib := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hU_mem (Eventually.mono hU_mem hmeas) hF_int hF'_meas hle hbound_int hdiff
  refine hleib.2.congr_deriv ?_
  have hderiv_s : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt (fun s' : ℝ =>
        -(Complex.exp (-(t : ℂ) * (-(a₀ : ℂ) + (s' : ℂ) * dirUp))
          * (Complex.log ((a₀ : ℂ) - (s' : ℂ) * dirUp)) ^ k)) (F' a₀ s) s := by
    intro s hs
    simpa only [F', neg_neg] using! (hasDerivAt_apex_s k t ha₀ hs).fun_neg
  have hlimTop : Tendsto (fun s : ℝ =>
      -(Complex.exp (-(t : ℂ) * (-(a₀ : ℂ) + (s : ℂ) * dirUp))
        * (Complex.log ((a₀ : ℂ) - (s : ℂ) * dirUp)) ^ k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun s : ℝ => Real.exp (t * (2 * a₀)) * Real.exp (-(t * dirUp.re) * s) * (C + s) ^ k) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      rw [norm_neg, norm_mul, norm_pow]
      have hlo : a₀ / 2 / Real.sqrt 2 ≤ ‖(a₀ : ℂ) - (s : ℂ) * dirUp‖ :=
        (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg 2)).trans
          (norm_sub_mul_dirUp_ge ha₀.le s)
      have hhi : ‖(a₀ : ℂ) - (s : ℂ) * dirUp‖ ≤ M + s := by
        have hs0 : 0 < s := hs
        calc ‖(a₀ : ℂ) - (s : ℂ) * dirUp‖
            ≤ ‖(a₀ : ℂ)‖ + ‖(s : ℂ) * dirUp‖ := norm_sub_le _ _
          _ = a₀ + s := by simp [abs_of_pos ha₀, abs_of_pos hs0, norm_dirUp]
          _ ≤ M + s := by linarith [le_max_right (1 : ℝ) (2 * a₀)]
      have hne : (a₀ : ℂ) - (s : ℂ) * dirUp ≠ 0 := by
        intro h
        rw [h, norm_zero] at hlo
        have hpos : 0 < a₀ / 2 / Real.sqrt 2 := by positivity
        linarith
      have hlog : ‖Complex.log ((a₀ : ℂ) - (s : ℂ) * dirUp)‖ ≤ C + s := by
        have h2 := norm_complex_log_le hne
        have h3 := abs_log_le_of_mem_Icc (by positivity) hlo hhi
        have h4 := abs_log_add_le M s (le_max_left 1 (2 * a₀)) hs.le
        simp only [C]; linarith
      have hexp : ‖Complex.exp (-(t : ℂ) * (-(a₀ : ℂ) + (s : ℂ) * dirUp))‖ ≤
          Real.exp (t * (2 * a₀)) * Real.exp (-(t * dirUp.re) * s) := by
        rw [Complex.norm_exp, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hre : (-(t : ℂ) * (-(a₀ : ℂ) + (s : ℂ) * dirUp)).re = t * a₀ - t * s * dirUp.re := by
          simp; ring
        rw [hre]; nlinarith
      exact mul_le_mul hexp (pow_le_pow_left₀ (norm_nonneg _) hlog k) (by positivity) (by positivity)
    · have hexp : ∀ s : ℝ, Real.exp (t * (2 * a₀)) * Real.exp (-(t * dirUp.re) * s) * (C + s) ^ k =
          ∑ j ∈ Finset.range (k + 1),
            Real.exp (t * (2 * a₀)) * (k.choose j : ℝ) * C ^ (k - j)
              * (s ^ j * Real.exp (-(t * dirUp.re) * s) * |Real.log s| ^ 0) := by
        intro s
        rw [add_comm C s, add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [pow_zero, mul_one]; ring
      simp_rw [hexp]
      simpa using tendsto_finset_sum (Finset.range (k + 1)) fun j _ =>
        (tendsto_pow_mul_exp_neg_mul_abs_log_pow_atTop htr j 0).const_mul _
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv_s hleib.1 hlimTop]
  simp

lemma apexIntegral_im_eq (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioi (0 : ℝ), apexIntegrand k t 1 s).im =
      (∫ s in Ioi (0 : ℝ),
        Complex.exp (-(t : ℂ) * (s : ℂ)) * ((Real.log s : ℂ) - (Real.pi : ℂ) * I) ^ k).im := by
  have hconst : ∀ a ∈ Ioi (0 : ℝ),
      (∫ s in Ioi (0 : ℝ), apexIntegrand k t a s).im =
        (∫ s in Ioi (0 : ℝ), apexIntegrand k t 1 s).im := by
    intro a ha
    have hder : ∀ x ∈ Ioi (0 : ℝ),
        HasDerivAt (fun a' : ℝ => (∫ s in Ioi (0 : ℝ), apexIntegrand k t a' s).im) 0 x := by
      intro x hx
      have h1 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_apexIntegral k ht hx))
      refine h1.congr_deriv ?_
      change (Complex.exp ((t : ℂ) * (x : ℂ)) * (Complex.log (x : ℂ)) ^ k).im = 0
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_log hx.le,
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hder x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hder x hx).deriv) ha (mem_Ioi.mpr zero_lt_one)
  have htr : 0 < t * dirUp.re := mul_pos ht dirUp_re_pos
  let dom : ℝ → ℝ := fun s =>
    Real.exp t * Real.exp (-(t * dirUp.re) * s)
      * (|Real.log s| + (|Real.log dirUp.im| + 1 + Real.pi + s)) ^ k
  have hdom_int : IntegrableOn dom (Ioi 0) := by
    set B : ℝ := |Real.log dirUp.im| + 1 + Real.pi
    have hexp : ∀ s : ℝ, dom s =
        ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k - j + 1),
          Real.exp t * (k.choose j : ℝ) * ((k - j).choose l : ℝ) * B ^ (k - j - l)
            * (s ^ l * Real.exp (-(t * dirUp.re) * s) * |Real.log s| ^ j) := by
      intro s
      have hdoms : dom s = Real.exp t * Real.exp (-(t * dirUp.re) * s) * (|Real.log s| + (s + B)) ^ k := by
        simp only [dom, B]; ring
      rw [hdoms, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_pow, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    have hexp' : dom = fun s : ℝ =>
        ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k - j + 1),
          Real.exp t * (k.choose j : ℝ) * ((k - j).choose l : ℝ) * B ^ (k - j - l)
            * (s ^ l * Real.exp (-(t * dirUp.re) * s) * |Real.log s| ^ j) := funext hexp
    rw [hexp']
    refine integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun l _ => ?_
    exact (integrableOn_Ioi_poly_exp_log htr l j).const_mul _
  have htend : Tendsto (fun a : ℝ => ∫ s in Ioi (0 : ℝ), apexIntegrand k t a s) (𝓝[>] 0)
      (𝓝 (∫ s in Ioi (0 : ℝ), rotIntegrand k t (Real.pi / 4) s)) := by
    refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
    · filter_upwards [self_mem_nhdsWithin] with a ha
      have hc : ContinuousOn (apexIntegrand k t a) (Ioi 0) := by
        refine ContinuousOn.mul (ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) ?_) continuousOn_const
        refine ContinuousOn.pow (fun s hs => ?_) k
        exact ((Complex.hasDerivAt_log (ray_neg_mem_slitPlane ha hs.le)).continuousAt).comp
          (f := fun s' : ℝ => (a : ℂ) - (s' : ℂ) * dirUp) (by fun_prop) |>.continuousWithinAt
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := hs
      have hlo : s * dirUp.im ≤ ‖(a : ℂ) - (s : ℂ) * dirUp‖ := norm_sub_mul_dirUp_ge_im hs0.le
      have hlo_pos : 0 < s * dirUp.im := mul_pos hs0 dirUp_im_pos
      have hne : (a : ℂ) - (s : ℂ) * dirUp ≠ 0 := by
        intro h; rw [h, norm_zero] at hlo; linarith
      have hhi : ‖(a : ℂ) - (s : ℂ) * dirUp‖ ≤ 1 + s := by
        calc ‖(a : ℂ) - (s : ℂ) * dirUp‖
            ≤ ‖(a : ℂ)‖ + ‖(s : ℂ) * dirUp‖ := norm_sub_le _ _
          _ = a + s := by simp [abs_of_pos ha.1, abs_of_pos hs0, norm_dirUp]
          _ ≤ 1 + s := by linarith [ha.2]
      have hlog : ‖Complex.log ((a : ℂ) - (s : ℂ) * dirUp)‖ ≤
          |Real.log s| + (|Real.log dirUp.im| + 1 + Real.pi + s) := by
        have h1 := norm_complex_log_le hne
        have h2 := abs_log_le_of_mem_Icc hlo_pos hlo hhi
        have h3 : |Real.log (s * dirUp.im)| ≤ |Real.log s| + |Real.log dirUp.im| := by
          rw [Real.log_mul hs.ne' dirUp_im_pos.ne']
          exact abs_add_le _ _
        have h4 := abs_log_add_le 1 s le_rfl hs.le
        linarith
      have hexp : ‖Complex.exp (-(t : ℂ) * (-(a : ℂ) + (s : ℂ) * dirUp))‖ ≤
          Real.exp t * Real.exp (-(t * dirUp.re) * s) := by
        rw [Complex.norm_exp, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hre : (-(t : ℂ) * (-(a : ℂ) + (s : ℂ) * dirUp)).re = t * a - t * s * dirUp.re := by
          simp; ring
        rw [hre]
        nlinarith [ha.2]
      simp only [apexIntegrand, dom, norm_mul, norm_pow, norm_dirUp, mul_one]
      exact mul_le_mul hexp (pow_le_pow_left₀ (norm_nonneg _) hlog k) (by positivity) (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hslit : -((s : ℂ) * dirUp) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        right
        simp only [neg_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
        exact neg_ne_zero.mpr (mul_pos hs dirUp_im_pos).ne'
      have hcont : ContinuousAt (fun a : ℝ => apexIntegrand k t a s) 0 := by
        unfold apexIntegrand
        refine ContinuousAt.mul (ContinuousAt.mul (by fun_prop) ?_) continuousAt_const
        refine ContinuousAt.pow ?_ k
        have h1 : ContinuousAt (fun a : ℝ => (a : ℂ) - (s : ℂ) * dirUp) 0 := by fun_prop
        have h2 : ((0 : ℝ) : ℂ) - (s : ℂ) * dirUp = -((s : ℂ) * dirUp) := by simp
        exact ((Complex.hasDerivAt_log (h2 ▸ hslit)).continuousAt).comp h1
      have hval : apexIntegrand k t 0 s = rotIntegrand k t (Real.pi / 4) s := by
        simp only [apexIntegrand, rotIntegrand, ofReal_zero, neg_zero, zero_add, zero_sub]
        rw [log_neg_mul_dirUp hs, dirUp_eq]
        ring_nf
      rw [← hval]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have htend_im := (Complex.continuous_im.continuousAt.tendsto.comp htend)
  have htend_const : Tendsto (fun a : ℝ => (∫ s in Ioi (0 : ℝ), apexIntegrand k t a s).im) (𝓝[>] 0)
      (𝓝 (∫ s in Ioi (0 : ℝ), apexIntegrand k t 1 s).im) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (hconst a ha).symm
  rw [tendsto_nhds_unique htend_const htend_im, rotIntegral_pi_div_four k ht]

/-! ### Section 6: Exact values of contour integrals with log and log^2 -/

lemma contour_log_pow_eq (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioi (0 : ℝ),
        Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * dirUp)) * (Complex.log (1 - (s : ℂ) * dirUp)) ^ k * dirUp)
      - (∫ s in Ioi (0 : ℝ),
        Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * dirDown)) * (Complex.log (1 - (s : ℂ) * dirDown)) ^ k * dirDown)
    = 2 * I * ((∫ s in Ioi (0 : ℝ),
        Complex.exp (-(t : ℂ) * (s : ℂ)) * ((Real.log s : ℂ) - (Real.pi : ℂ) * I) ^ k).im : ℂ) := by
  have hconj : (∫ s in Ioi (0 : ℝ),
      Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * dirDown)) * (Complex.log (1 - (s : ℂ) * dirDown)) ^ k * dirDown)
      = starRingEnd ℂ (∫ s in Ioi (0 : ℝ),
          Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * dirUp)) * (Complex.log (1 - (s : ℂ) * dirUp)) ^ k * dirUp) := by
    rw [← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have harg : (1 - (s : ℂ) * dirUp).arg ≠ Real.pi := by
      intro h
      have him : (1 - (s : ℂ) * dirUp).im = 0 := (Complex.arg_eq_pi_iff.mp h).2
      simp only [sub_im, one_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_sub] at him
      linarith [mul_pos hs dirUp_im_pos]
    have hlogc : Complex.log (1 - (s : ℂ) * dirDown) =
        starRingEnd ℂ (Complex.log (1 - (s : ℂ) * dirUp)) := by
      rw [← Complex.log_conj _ harg]
      simp [conj_dirUp]
    simp only [map_mul, map_pow, ← Complex.exp_conj, map_add, map_neg, map_one, Complex.conj_ofReal,
      conj_dirUp, hlogc]
  rw [hconj, Complex.sub_conj]
  have h1 : (∫ s in Ioi (0 : ℝ),
      Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * dirUp)) * (Complex.log (1 - (s : ℂ) * dirUp)) ^ k * dirUp)
      = ∫ s in Ioi (0 : ℝ), apexIntegrand k t 1 s := by
    simp [apexIntegrand]
  rw [h1, apexIntegral_im_eq k ht]
  push_cast
  ring

lemma contour_log_one {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioi (0 : ℝ),
        Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * dirUp)) * Complex.log (1 - (s : ℂ) * dirUp) * dirUp)
      - (∫ s in Ioi (0 : ℝ),
        Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * dirDown)) * Complex.log (1 - (s : ℂ) * dirDown) * dirDown)
    = -2 * (Real.pi : ℂ) * I / (t : ℂ) := by
  have h := contour_log_pow_eq 1 ht
  simp only [pow_one] at h
  rw [h]
  have hint : IntegrableOn (fun s : ℝ =>
      Complex.exp (-(t : ℂ) * (s : ℂ)) * ((Real.log s : ℂ) - (Real.pi : ℂ) * I)) (Ioi 0) := by
    have h1 := integrableOn_abs_log_add_pi_pow ht 0 1
    refine h1.mono' ?_ ?_
    · exact ((Continuous.continuousOn (by fun_prop)).mul
        ((ContinuousOn.comp continuous_ofReal.continuousOn
          (Real.continuousOn_log.mono fun x hx => ne_of_gt hx) (mapsTo_univ _ _)).sub
          continuousOn_const)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(t : ℂ) * (s : ℂ)).re = -t * s := by simp
      rw [hre, pow_zero, one_mul, pow_one]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have := Complex.norm_le_abs_re_add_abs_im ((Real.log s : ℂ) - (Real.pi : ℂ) * I)
      simpa [abs_of_pos Real.pi_pos] using this
  have him : (∫ s in Ioi (0 : ℝ),
      Complex.exp (-(t : ℂ) * (s : ℂ)) * ((Real.log s : ℂ) - (Real.pi : ℂ) * I)).im
      = -Real.pi / t := by
    change Complex.imCLM (∫ s in Ioi (0 : ℝ),
      Complex.exp (-(t : ℂ) * (s : ℂ)) * ((Real.log s : ℂ) - (Real.pi : ℂ) * I)) = -Real.pi / t
    rw [← Complex.imCLM.integral_comp_comm hint]
    have hfun : ∀ s : ℝ,
        Complex.imCLM (Complex.exp (-(t : ℂ) * (s : ℂ)) * ((Real.log s : ℂ) - (Real.pi : ℂ) * I))
        = (-Real.pi) * Real.exp (-t * s) := by
      intro s
      change (Complex.exp (-(t : ℂ) * (s : ℂ)) * ((Real.log s : ℂ) - (Real.pi : ℂ) * I)).im = _
      have hexp : Complex.exp (-(t : ℂ) * (s : ℂ)) = (Real.exp (-t * s) : ℂ) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
      rw [hexp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      simp [mul_comm]
    simp_rw [hfun]
    rw [integral_const_mul, integral_exp_neg_mul ht]
    ring
  rw [him]
  push_cast
  ring

lemma contour_log_two {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioi (0 : ℝ),
        Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * dirUp)) * (Complex.log (1 - (s : ℂ) * dirUp)) ^ 2 * dirUp)
      - (∫ s in Ioi (0 : ℝ),
        Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * dirDown)) * (Complex.log (1 - (s : ℂ) * dirDown)) ^ 2 * dirDown)
    = 4 * (Real.pi : ℂ) * I * ((Real.eulerMascheroniConstant : ℂ) + (Real.log t : ℂ)) / (t : ℂ) := by
  have h := contour_log_pow_eq 2 ht
  rw [h]
  have hint : IntegrableOn (fun s : ℝ =>
      Complex.exp (-(t : ℂ) * (s : ℂ)) * ((Real.log s : ℂ) - (Real.pi : ℂ) * I) ^ 2) (Ioi 0) := by
    have h1 := integrableOn_abs_log_add_pi_pow ht 0 2
    refine h1.mono' ?_ ?_
    · exact ((Continuous.continuousOn (by fun_prop)).mul
        (((ContinuousOn.comp continuous_ofReal.continuousOn
          (Real.continuousOn_log.mono fun x hx => ne_of_gt hx) (mapsTo_univ _ _)).sub
          continuousOn_const).pow 2)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      rw [norm_mul, norm_pow, Complex.norm_exp]
      have hre : (-(t : ℂ) * (s : ℂ)).re = -t * s := by simp
      rw [hre, pow_zero, one_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have h2 := Complex.norm_le_abs_re_add_abs_im ((Real.log s : ℂ) - (Real.pi : ℂ) * I)
      have h3 : ‖(Real.log s : ℂ) - (Real.pi : ℂ) * I‖ ≤ |Real.log s| + Real.pi := by
        simpa [abs_of_pos Real.pi_pos] using h2
      exact pow_le_pow_left₀ (norm_nonneg _) h3 2
  have him : (∫ s in Ioi (0 : ℝ),
      Complex.exp (-(t : ℂ) * (s : ℂ)) * ((Real.log s : ℂ) - (Real.pi : ℂ) * I) ^ 2).im
      = 2 * Real.pi * (Real.eulerMascheroniConstant + Real.log t) / t := by
    change Complex.imCLM (∫ s in Ioi (0 : ℝ),
      Complex.exp (-(t : ℂ) * (s : ℂ)) * ((Real.log s : ℂ) - (Real.pi : ℂ) * I) ^ 2) = _
    rw [← Complex.imCLM.integral_comp_comm hint]
    have hfun : ∀ s : ℝ,
        Complex.imCLM (Complex.exp (-(t : ℂ) * (s : ℂ)) * ((Real.log s : ℂ) - (Real.pi : ℂ) * I) ^ 2)
        = (-2 * Real.pi) * (Real.exp (-t * s) * Real.log s) := by
      intro s
      change (Complex.exp (-(t : ℂ) * (s : ℂ)) * ((Real.log s : ℂ) - (Real.pi : ℂ) * I) ^ 2).im = _
      have hexp : Complex.exp (-(t : ℂ) * (s : ℂ)) = (Real.exp (-t * s) : ℂ) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
      rw [hexp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      simp [sq]
      ring
    simp_rw [hfun]
    rw [integral_const_mul, integral_exp_neg_mul_log ht]
    ring
  rw [him]
  push_cast
  ring

/-! ### Section 7: Integration by parts along the rays and induction on m -/

noncomputable def Jray (d : ℂ) (t : ℝ) (m : ℕ) (s : ℝ) : ℂ :=
  Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * d)) * ((1 - (s : ℂ) * d) ^ m)⁻¹ * d

noncomputable def Lray (d : ℂ) (t : ℝ) (m : ℕ) (s : ℝ) : ℂ :=
  Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * d)) * ((1 - (s : ℂ) * d) ^ m)⁻¹
    * Complex.log (1 - (s : ℂ) * d) * d

lemma ray_mem_slitPlane_both {d : ℂ} (hd : d = dirUp ∨ d = dirDown) {s : ℝ} (hs : 0 ≤ s) :
    1 - (s : ℂ) * d ∈ Complex.slitPlane := by
  rcases hd with rfl | rfl
  · simpa using ray_neg_mem_slitPlane one_pos hs
  · simpa using ray_neg_down_mem_slitPlane one_pos hs

lemma norm_ray_ge_both {d : ℂ} (hd : d = dirUp ∨ d = dirDown) (s : ℝ) :
    1 / Real.sqrt 2 ≤ ‖1 - (s : ℂ) * d‖ := by
  rcases hd with rfl | rfl
  · simpa using norm_sub_mul_dirUp_ge zero_le_one s
  · simpa using norm_sub_mul_dirDown_ge zero_le_one s

lemma norm_d_eq_one {d : ℂ} (hd : d = dirUp ∨ d = dirDown) : ‖d‖ = 1 := by
  rcases hd with rfl | rfl
  · exact norm_dirUp
  · exact norm_dirDown

lemma re_d_eq {d : ℂ} (hd : d = dirUp ∨ d = dirDown) : d.re = dirUp.re := by
  rcases hd with rfl | rfl
  · rfl
  · rw [← conj_dirUp, Complex.conj_re]

lemma integrableOn_Jray {d : ℂ} (hd : d = dirUp ∨ d = dirDown) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    IntegrableOn (Jray d t m) (Ioi 0) := by
  have htr : 0 < t * dirUp.re := mul_pos ht dirUp_re_pos
  have hdom : IntegrableOn (fun s : ℝ =>
      Real.exp t * (Real.sqrt 2) ^ m * Real.exp (-(t * dirUp.re) * s)) (Ioi 0) := by
    change Integrable _ _
    have := integrableOn_exp_mul_Ioi (a := -(t * dirUp.re)) (by linarith) 0
    simpa only [neg_mul] using this.const_mul (Real.exp t * (Real.sqrt 2) ^ m)
  refine hdom.mono' ?_ ?_
  · have hc : ContinuousOn (Jray d t m) (Ioi 0) := by
      refine ContinuousOn.mul (ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) ?_) continuousOn_const
      refine ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun s hs => ?_
      exact pow_ne_zero m (Complex.slitPlane_ne_zero (ray_mem_slitPlane_both hd hs.le))
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    have hlo : 1 / Real.sqrt 2 ≤ ‖1 - (s : ℂ) * d‖ := norm_ray_ge_both hd s
    have hinv : ‖((1 - (s : ℂ) * d) ^ m)⁻¹‖ ≤ (Real.sqrt 2) ^ m := by
      rw [norm_inv, norm_pow, ← inv_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ m
      have := inv_anti₀ (by positivity) hlo
      simpa using this
    have hexp : ‖Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * d))‖ =
        Real.exp t * Real.exp (-(t * dirUp.re) * s) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      congr 1
      have hre : (-(t : ℂ) * (-1 + (s : ℂ) * d)).re = t - t * s * d.re := by simp; ring
      rw [hre, re_d_eq hd]; ring
    simp only [Jray, norm_mul, norm_d_eq_one hd, mul_one, hexp]
    calc Real.exp t * Real.exp (-(t * dirUp.re) * s) * ‖((1 - (s : ℂ) * d) ^ m)⁻¹‖
        ≤ Real.exp t * Real.exp (-(t * dirUp.re) * s) * (Real.sqrt 2) ^ m :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = Real.exp t * (Real.sqrt 2) ^ m * Real.exp (-(t * dirUp.re) * s) := by ring

lemma integrableOn_Lray_pow {d : ℂ} (hd : d = dirUp ∨ d = dirDown) {t : ℝ} (ht : 0 < t) (m k : ℕ) :
    IntegrableOn (fun s : ℝ =>
      Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * d)) * ((1 - (s : ℂ) * d) ^ m)⁻¹
        * (Complex.log (1 - (s : ℂ) * d)) ^ k * d) (Ioi 0) := by
  have htr : 0 < t * dirUp.re := mul_pos ht dirUp_re_pos
  set C : ℝ := |Real.log (1 / Real.sqrt 2)| + Real.pi + 1
  have hdom := (integrableOn_Ioi_poly_add_exp htr C k).const_mul (Real.exp t * (Real.sqrt 2) ^ m)
  refine hdom.mono' ?_ ?_
  · have hlogc : ContinuousOn (fun s : ℝ => Complex.log (1 - (s : ℂ) * d)) (Ioi 0) :=
      fun s hs => ((Complex.hasDerivAt_log (ray_mem_slitPlane_both hd hs.le)).continuousAt).comp
        (f := fun s' : ℝ => 1 - (s' : ℂ) * d) (by fun_prop) |>.continuousWithinAt
    have hinvc : ContinuousOn (fun s : ℝ => ((1 - (s : ℂ) * d) ^ m)⁻¹) (Ioi 0) :=
      ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun s hs =>
        pow_ne_zero m (Complex.slitPlane_ne_zero (ray_mem_slitPlane_both hd hs.le))
    exact (((Continuous.continuousOn (by fun_prop)).mul hinvc).mul (hlogc.pow k) |>.mul
      continuousOn_const).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hlo : 1 / Real.sqrt 2 ≤ ‖1 - (s : ℂ) * d‖ := norm_ray_ge_both hd s
    have hlo_pos : 0 < 1 / Real.sqrt 2 := by positivity
    have hne : 1 - (s : ℂ) * d ≠ 0 := Complex.slitPlane_ne_zero (ray_mem_slitPlane_both hd hs.le)
    have hhi : ‖1 - (s : ℂ) * d‖ ≤ 1 + s := by
      have hs0 : 0 < s := hs
      calc ‖1 - (s : ℂ) * d‖
          ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * d‖ := norm_sub_le _ _
        _ = 1 + s := by simp [abs_of_pos hs0, norm_d_eq_one hd]
    have hlog : ‖Complex.log (1 - (s : ℂ) * d)‖ ≤ C + s := by
      have h1 := norm_complex_log_le hne
      have h2 := abs_log_le_of_mem_Icc hlo_pos hlo hhi
      have h3 := abs_log_add_le 1 s le_rfl hs.le
      simp only [C]; linarith
    have hinv : ‖((1 - (s : ℂ) * d) ^ m)⁻¹‖ ≤ (Real.sqrt 2) ^ m := by
      rw [norm_inv, norm_pow, ← inv_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ m
      simpa using inv_anti₀ hlo_pos hlo
    have hexp : ‖Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * d))‖ =
        Real.exp t * Real.exp (-(t * dirUp.re) * s) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      congr 1
      have hre : (-(t : ℂ) * (-1 + (s : ℂ) * d)).re = t - t * s * d.re := by simp; ring
      rw [hre, re_d_eq hd]; ring
    simp only [norm_mul, norm_pow, norm_d_eq_one hd, mul_one, hexp]
    calc Real.exp t * Real.exp (-(t * dirUp.re) * s) * ‖((1 - (s : ℂ) * d) ^ m)⁻¹‖
          * ‖Complex.log (1 - (s : ℂ) * d)‖ ^ k
        ≤ Real.exp t * Real.exp (-(t * dirUp.re) * s) * (Real.sqrt 2) ^ m * (C + s) ^ k := by
          gcongr
      _ = Real.exp t * (Real.sqrt 2) ^ m * (Real.exp (-(t * dirUp.re) * s) * (C + s) ^ k) := by ring

lemma tendsto_ray_boundary_atTop {d : ℂ} (hd : d = dirUp ∨ d = dirDown) {t : ℝ} (ht : 0 < t)
    (m k : ℕ) :
    Tendsto (fun s : ℝ =>
      Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * d)) * ((1 - (s : ℂ) * d) ^ m)⁻¹
        * (Complex.log (1 - (s : ℂ) * d)) ^ k) atTop (𝓝 0) := by
  have htr : 0 < t * dirUp.re := mul_pos ht dirUp_re_pos
  set C : ℝ := |Real.log (1 / Real.sqrt 2)| + Real.pi + 1
  refine squeeze_zero_norm'
    (a := fun s : ℝ => Real.exp t * (Real.sqrt 2) ^ m * Real.exp (-(t * dirUp.re) * s) * (C + s) ^ k) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hlo : 1 / Real.sqrt 2 ≤ ‖1 - (s : ℂ) * d‖ := norm_ray_ge_both hd s
    have hlo_pos : 0 < 1 / Real.sqrt 2 := by positivity
    have hne : 1 - (s : ℂ) * d ≠ 0 := Complex.slitPlane_ne_zero (ray_mem_slitPlane_both hd hs.le)
    have hhi : ‖1 - (s : ℂ) * d‖ ≤ 1 + s := by
      calc ‖1 - (s : ℂ) * d‖ ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * d‖ := norm_sub_le _ _
        _ = 1 + s := by simp [abs_of_pos hs, norm_d_eq_one hd]
    have hlog : ‖Complex.log (1 - (s : ℂ) * d)‖ ≤ C + s := by
      have h1 := norm_complex_log_le hne
      have h2 := abs_log_le_of_mem_Icc hlo_pos hlo hhi
      have h3 := abs_log_add_le 1 s le_rfl hs.le
      simp only [C]; linarith
    have hinv : ‖((1 - (s : ℂ) * d) ^ m)⁻¹‖ ≤ (Real.sqrt 2) ^ m := by
      rw [norm_inv, norm_pow, ← inv_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ m
      simpa using inv_anti₀ hlo_pos hlo
    have hexp : ‖Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * d))‖ =
        Real.exp t * Real.exp (-(t * dirUp.re) * s) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      congr 1
      have hre : (-(t : ℂ) * (-1 + (s : ℂ) * d)).re = t - t * s * d.re := by simp; ring
      rw [hre, re_d_eq hd]; ring
    simp only [norm_mul, norm_pow, hexp]
    calc Real.exp t * Real.exp (-(t * dirUp.re) * s) * ‖((1 - (s : ℂ) * d) ^ m)⁻¹‖
          * ‖Complex.log (1 - (s : ℂ) * d)‖ ^ k
        ≤ Real.exp t * Real.exp (-(t * dirUp.re) * s) * (Real.sqrt 2) ^ m * (C + s) ^ k := by
          gcongr
      _ = Real.exp t * (Real.sqrt 2) ^ m * Real.exp (-(t * dirUp.re) * s) * (C + s) ^ k := by ring
  · have hexp : ∀ s : ℝ, Real.exp t * (Real.sqrt 2) ^ m * Real.exp (-(t * dirUp.re) * s) * (C + s) ^ k =
        ∑ j ∈ Finset.range (k + 1),
          Real.exp t * (Real.sqrt 2) ^ m * (k.choose j : ℝ) * C ^ (k - j)
            * (s ^ j * Real.exp (-(t * dirUp.re) * s) * |Real.log s| ^ 0) := by
      intro s
      rw [add_comm C s, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [pow_zero, mul_one]; ring
    simp_rw [hexp]
    simpa using tendsto_finset_sum (Finset.range (k + 1)) fun j _ =>
      (tendsto_pow_mul_exp_neg_mul_abs_log_pow_atTop htr j 0).const_mul _

lemma ibp_J_base {d : ℂ} (hd : d = dirUp ∨ d = dirDown) {t : ℝ} (ht : 0 < t) :
    ∫ s in Ioi (0 : ℝ), Jray d t 1 s =
      -(t : ℂ) * ∫ s in Ioi (0 : ℝ),
        Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * d)) * Complex.log (1 - (s : ℂ) * d) * d := by
  have hderiv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt (fun s' : ℝ =>
        -(Complex.exp (-(t : ℂ) * (-1 + (s' : ℂ) * d)) * Complex.log (1 - (s' : ℂ) * d)))
        ((t : ℂ) * (Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * d)) * Complex.log (1 - (s : ℂ) * d) * d)
          + Jray d t 1 s) s := by
    intro s hs
    have hs' : HasDerivAt (fun s' : ℝ => (s' : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have hexp : HasDerivAt (fun s' : ℝ => Complex.exp (-(t : ℂ) * (-1 + (s' : ℂ) * d)))
        ((-(t : ℂ) * d) * Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * d))) s := by
      have h1 := ((hs'.mul_const d).const_add (-1 : ℂ)).const_mul (-(t : ℂ))
      simpa [mul_comm] using h1.cexp
    have hlog : HasDerivAt (fun s' : ℝ => Complex.log (1 - (s' : ℂ) * d))
        (-d / (1 - (s : ℂ) * d)) s := by
      have := ((hs'.mul_const d).const_sub (1 : ℂ)).clog_real (ray_mem_slitPlane_both hd hs)
      simpa using this
    refine (hexp.mul hlog).neg.congr_deriv ?_
    simp only [Jray, pow_one, div_eq_mul_inv]
    ring
  have hint1 : IntegrableOn (fun s : ℝ =>
      (t : ℂ) * (Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * d)) * Complex.log (1 - (s : ℂ) * d) * d)) (Ioi 0) := by
    change Integrable _ _
    have := (integrableOn_Lray_pow hd ht 0 1).const_mul (t : ℂ)
    simpa only [pow_zero, inv_one, mul_one, pow_one] using this
  have hint2 := integrableOn_Jray hd ht 1
  have hlim : Tendsto (fun s : ℝ =>
      -(Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * d)) * Complex.log (1 - (s : ℂ) * d))) atTop (𝓝 0) := by
    have := (tendsto_ray_boundary_atTop hd ht 0 1).neg
    simpa only [pow_zero, inv_one, mul_one, pow_one, neg_zero] using this
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.add hint2) hlim
  simp only [ofReal_zero, zero_mul, sub_zero, Complex.log_one, mul_zero, neg_zero] at hftc
  rw [integral_add hint1 hint2, integral_const_mul] at hftc
  linear_combination hftc

lemma ibp_L_base {d : ℂ} (hd : d = dirUp ∨ d = dirDown) {t : ℝ} (ht : 0 < t) :
    2 * ∫ s in Ioi (0 : ℝ), Lray d t 1 s =
      -(t : ℂ) * ∫ s in Ioi (0 : ℝ),
        Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * d)) * (Complex.log (1 - (s : ℂ) * d)) ^ 2 * d := by
  have hderiv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt (fun s' : ℝ =>
        -(Complex.exp (-(t : ℂ) * (-1 + (s' : ℂ) * d)) * (Complex.log (1 - (s' : ℂ) * d)) ^ 2))
        ((t : ℂ) * (Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * d)) * (Complex.log (1 - (s : ℂ) * d)) ^ 2 * d)
          + 2 * Lray d t 1 s) s := by
    intro s hs
    have hs' : HasDerivAt (fun s' : ℝ => (s' : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have hexp : HasDerivAt (fun s' : ℝ => Complex.exp (-(t : ℂ) * (-1 + (s' : ℂ) * d)))
        ((-(t : ℂ) * d) * Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * d))) s := by
      have h1 := ((hs'.mul_const d).const_add (-1 : ℂ)).const_mul (-(t : ℂ))
      simpa [mul_comm] using h1.cexp
    have hlog : HasDerivAt (fun s' : ℝ => (Complex.log (1 - (s' : ℂ) * d)) ^ 2)
        (2 * Complex.log (1 - (s : ℂ) * d) * (-d / (1 - (s : ℂ) * d))) s := by
      have h1 : HasDerivAt (fun s' : ℝ => Complex.log (1 - (s' : ℂ) * d))
          (-d / (1 - (s : ℂ) * d)) s := by
        have := ((hs'.mul_const d).const_sub (1 : ℂ)).clog_real (ray_mem_slitPlane_both hd hs)
        simpa using this
      simpa using! h1.fun_pow 2
    refine (hexp.mul hlog).neg.congr_deriv ?_
    simp only [Lray, pow_one, div_eq_mul_inv]
    ring
  have hint1 : IntegrableOn (fun s : ℝ =>
      (t : ℂ) * (Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * d)) * (Complex.log (1 - (s : ℂ) * d)) ^ 2 * d)) (Ioi 0) := by
    change Integrable _ _
    have := (integrableOn_Lray_pow hd ht 0 2).const_mul (t : ℂ)
    simpa only [pow_zero, inv_one, mul_one] using this
  have hint2 : IntegrableOn (fun s : ℝ => 2 * Lray d t 1 s) (Ioi 0) := by
    change Integrable _ _
    have := (integrableOn_Lray_pow hd ht 1 1).const_mul (2 : ℂ)
    simpa only [Lray, pow_one] using this
  have hlim : Tendsto (fun s : ℝ =>
      -(Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * d)) * (Complex.log (1 - (s : ℂ) * d)) ^ 2)) atTop (𝓝 0) := by
    have := (tendsto_ray_boundary_atTop hd ht 0 2).neg
    simpa only [pow_zero, inv_one, mul_one, neg_zero] using this
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.add hint2) hlim
  simp only [ofReal_zero, zero_mul, sub_zero, Complex.log_one, zero_pow two_ne_zero, mul_zero, neg_zero] at hftc
  rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul] at hftc
  linear_combination hftc

lemma ibp_J_step {d : ℂ} (hd : d = dirUp ∨ d = dirDown) {t : ℝ} (ht : 0 < t) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℂ) * (∫ s in Ioi (0 : ℝ), Jray d t (m + 1) s)
      - (t : ℂ) * (∫ s in Ioi (0 : ℝ), Jray d t m s) = -Complex.exp (t : ℂ) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  have hderiv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt (fun s' : ℝ =>
        Complex.exp (-(t : ℂ) * (-1 + (s' : ℂ) * d)) * ((1 - (s' : ℂ) * d) ^ (k + 1))⁻¹)
        (((k + 1 : ℕ) : ℂ) * Jray d t (k + 2) s - (t : ℂ) * Jray d t (k + 1) s) s := by
    intro s hs
    have hs' : HasDerivAt (fun s' : ℝ => (s' : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have hne : 1 - (s : ℂ) * d ≠ 0 := Complex.slitPlane_ne_zero (ray_mem_slitPlane_both hd hs)
    have hlin : HasDerivAt (fun s' : ℝ => 1 - (s' : ℂ) * d) (-d) s := by
      simpa using (hs'.mul_const d).const_sub (1 : ℂ)
    have hexp : HasDerivAt (fun s' : ℝ => Complex.exp (-(t : ℂ) * (-1 + (s' : ℂ) * d)))
        ((-(t : ℂ) * d) * Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * d))) s := by
      have h1 := ((hs'.mul_const d).const_add (-1 : ℂ)).const_mul (-(t : ℂ))
      simpa [mul_comm] using h1.cexp
    have hpow : HasDerivAt (fun s' : ℝ => ((1 - (s' : ℂ) * d) ^ (k + 1))⁻¹)
        (-(((k + 1 : ℕ) : ℂ) * (1 - (s : ℂ) * d) ^ k * (-d)) / ((1 - (s : ℂ) * d) ^ (k + 1)) ^ 2) s := by
      have h1 : HasDerivAt (fun s' : ℝ => (1 - (s' : ℂ) * d) ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * (1 - (s : ℂ) * d) ^ k * (-d)) s := by
        simpa using! hlin.fun_pow (k + 1)
      exact h1.inv (pow_ne_zero (k + 1) hne)
    refine (hexp.fun_mul hpow).congr_deriv ?_
    simp only [Jray, pow_succ]
    have hk_ne : (1 - (s : ℂ) * d) ^ k ≠ 0 := pow_ne_zero k hne
    field_simp [hne, hk_ne]
    ring
  have hint1 := (integrableOn_Jray hd ht (k + 2)).const_mul ((k + 1 : ℕ) : ℂ)
  have hint2 := (integrableOn_Jray hd ht (k + 1)).const_mul (t : ℂ)
  have hlim : Tendsto (fun s : ℝ =>
      Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * d)) * ((1 - (s : ℂ) * d) ^ (k + 1))⁻¹) atTop (𝓝 0) := by
    simpa only [pow_zero, mul_one] using tendsto_ray_boundary_atTop hd ht (k + 1) 0
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub hint2) hlim
  rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul] at hftc
  simpa using hftc

lemma ibp_L_step {d : ℂ} (hd : d = dirUp ∨ d = dirDown) {t : ℝ} (ht : 0 < t) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℂ) * (∫ s in Ioi (0 : ℝ), Lray d t (m + 1) s)
      - (t : ℂ) * (∫ s in Ioi (0 : ℝ), Lray d t m s)
      - (∫ s in Ioi (0 : ℝ), Jray d t (m + 1) s) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  have hderiv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt (fun s' : ℝ =>
        Complex.exp (-(t : ℂ) * (-1 + (s' : ℂ) * d)) * ((1 - (s' : ℂ) * d) ^ (k + 1))⁻¹
          * Complex.log (1 - (s' : ℂ) * d))
        (((k + 1 : ℕ) : ℂ) * Lray d t (k + 2) s - (t : ℂ) * Lray d t (k + 1) s - Jray d t (k + 2) s) s := by
    intro s hs
    have hs' : HasDerivAt (fun s' : ℝ => (s' : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have hne : 1 - (s : ℂ) * d ≠ 0 := Complex.slitPlane_ne_zero (ray_mem_slitPlane_both hd hs)
    have hlin : HasDerivAt (fun s' : ℝ => 1 - (s' : ℂ) * d) (-d) s := by
      simpa using (hs'.mul_const d).const_sub (1 : ℂ)
    have hexp : HasDerivAt (fun s' : ℝ => Complex.exp (-(t : ℂ) * (-1 + (s' : ℂ) * d)))
        ((-(t : ℂ) * d) * Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * d))) s := by
      have h1 := ((hs'.mul_const d).const_add (-1 : ℂ)).const_mul (-(t : ℂ))
      simpa [mul_comm] using h1.cexp
    have hpow : HasDerivAt (fun s' : ℝ => ((1 - (s' : ℂ) * d) ^ (k + 1))⁻¹)
        (-(((k + 1 : ℕ) : ℂ) * (1 - (s : ℂ) * d) ^ k * (-d)) / ((1 - (s : ℂ) * d) ^ (k + 1)) ^ 2) s := by
      have h1 : HasDerivAt (fun s' : ℝ => (1 - (s' : ℂ) * d) ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * (1 - (s : ℂ) * d) ^ k * (-d)) s := by
        simpa using! hlin.fun_pow (k + 1)
      exact h1.inv (pow_ne_zero (k + 1) hne)
    have hlog : HasDerivAt (fun s' : ℝ => Complex.log (1 - (s' : ℂ) * d))
        (-d / (1 - (s : ℂ) * d)) s :=
      hlin.clog_real (ray_mem_slitPlane_both hd hs)
    refine ((hexp.fun_mul hpow).fun_mul hlog).congr_deriv ?_
    simp only [Lray, Jray, pow_succ]
    have hk_ne : (1 - (s : ℂ) * d) ^ k ≠ 0 := pow_ne_zero k hne
    field_simp [hne, hk_ne]
    ring
  have hint1 : IntegrableOn (fun s : ℝ => ((k + 1 : ℕ) : ℂ) * Lray d t (k + 2) s) (Ioi 0) := by
    change Integrable _ _
    simpa only [Lray, pow_one] using (integrableOn_Lray_pow hd ht (k + 2) 1).const_mul ((k + 1 : ℕ) : ℂ)
  have hint2 : IntegrableOn (fun s : ℝ => (t : ℂ) * Lray d t (k + 1) s) (Ioi 0) := by
    change Integrable _ _
    simpa only [Lray, pow_one] using (integrableOn_Lray_pow hd ht (k + 1) 1).const_mul (t : ℂ)
  have hint3 := integrableOn_Jray hd ht (k + 2)
  have hint12 : IntegrableOn (fun s : ℝ => ((k + 1 : ℕ) : ℂ) * Lray d t (k + 2) s - (t : ℂ) * Lray d t (k + 1) s) (Ioi 0) :=
    hint1.sub hint2
  have hlim : Tendsto (fun s : ℝ =>
      Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * d)) * ((1 - (s : ℂ) * d) ^ (k + 1))⁻¹
        * Complex.log (1 - (s : ℂ) * d)) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_ray_boundary_atTop hd ht (k + 1) 1
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint12.sub hint3) hlim
  rw [integral_sub hint12 hint3, integral_sub hint1 hint2,
    integral_const_mul, integral_const_mul] at hftc
  simpa using hftc

lemma J_contour_eq {t : ℝ} (ht : 0 < t) :
    ∀ n : ℕ,
      (∫ s in Ioi (0 : ℝ), Jray dirUp t (n + 1) s) - (∫ s in Ioi (0 : ℝ), Jray dirDown t (n + 1) s)
      = 2 * (Real.pi : ℂ) * I * (t : ℂ) ^ n / (n.factorial : ℂ) := by
  intro n
  induction n with
  | zero =>
    rw [ibp_J_base (Or.inl rfl) ht, ibp_J_base (Or.inr rfl) ht, ← mul_sub, contour_log_one ht]
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp [ht_ne]
    ring
  | succ n ih =>
    have hup := ibp_J_step (Or.inl rfl) ht (Nat.succ_pos n)
    have hdn := ibp_J_step (Or.inr rfl) ht (Nat.succ_pos n)
    have hsub : ((n + 1 : ℕ) : ℂ) * ((∫ s in Ioi (0 : ℝ), Jray dirUp t (n + 2) s)
        - (∫ s in Ioi (0 : ℝ), Jray dirDown t (n + 2) s))
        = (t : ℂ) * ((∫ s in Ioi (0 : ℝ), Jray dirUp t (n + 1) s)
          - (∫ s in Ioi (0 : ℝ), Jray dirDown t (n + 1) s)) := by
      linear_combination hup - hdn
    rw [ih] at hsub
    have hn_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfac_succ : ((n + 1).factorial : ℂ) = ((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac_succ]
    apply mul_left_cancel₀ hn_ne
    rw [hsub]
    field_simp [hn_ne, hfac_ne]
    push_cast
    ring

lemma L_contour_eq {t : ℝ} (ht : 0 < t) :
    ∀ n : ℕ,
      (∫ s in Ioi (0 : ℝ), Lray dirUp t (n + 1) s) - (∫ s in Ioi (0 : ℝ), Lray dirDown t (n + 1) s)
      = 2 * (Real.pi : ℂ) * I * (t : ℂ) ^ n
          * (-(Real.eulerMascheroniConstant : ℂ) + ((harmonic n : ℚ) : ℂ) - (Real.log t : ℂ))
          / (n.factorial : ℂ) := by
  intro n
  induction n with
  | zero =>
    have hup := ibp_L_base (Or.inl rfl) ht
    have hdn := ibp_L_base (Or.inr rfl) ht
    have hsub : 2 * ((∫ s in Ioi (0 : ℝ), Lray dirUp t 1 s) - (∫ s in Ioi (0 : ℝ), Lray dirDown t 1 s))
        = -(t : ℂ) * ((∫ s in Ioi (0 : ℝ),
            Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * dirUp)) * (Complex.log (1 - (s : ℂ) * dirUp)) ^ 2 * dirUp)
          - (∫ s in Ioi (0 : ℝ),
            Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * dirDown)) * (Complex.log (1 - (s : ℂ) * dirDown)) ^ 2 * dirDown)) := by
      linear_combination hup - hdn
    rw [contour_log_two ht] at hsub
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    simp only [pow_zero, mul_one, harmonic_zero, Rat.cast_zero, add_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    rw [hsub]
    field_simp [ht_ne]
    ring
  | succ n ih =>
    have hup := ibp_L_step (Or.inl rfl) ht (Nat.succ_pos n)
    have hdn := ibp_L_step (Or.inr rfl) ht (Nat.succ_pos n)
    have hsub : ((n + 1 : ℕ) : ℂ) * ((∫ s in Ioi (0 : ℝ), Lray dirUp t (n + 2) s)
        - (∫ s in Ioi (0 : ℝ), Lray dirDown t (n + 2) s))
        = (t : ℂ) * ((∫ s in Ioi (0 : ℝ), Lray dirUp t (n + 1) s)
            - (∫ s in Ioi (0 : ℝ), Lray dirDown t (n + 1) s))
          + ((∫ s in Ioi (0 : ℝ), Jray dirUp t (n + 2) s)
            - (∫ s in Ioi (0 : ℝ), Jray dirDown t (n + 2) s)) := by
      linear_combination hup - hdn
    rw [ih, J_contour_eq ht (n + 1)] at hsub
    have hn_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfac_succ : ((n + 1).factorial : ℂ) = ((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [harmonic_succ]
    push_cast
    rw [hfac_succ] at hsub ⊢
    apply mul_left_cancel₀ hn_ne
    rw [hsub]
    field_simp [hn_ne, hfac_ne]
    push_cast
    ring

end OMA.P_mo_232186

theorem OMA.solution : type_of% @OMA.S_mo_232186.main := by
  intro m hm t ht
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  have hup : (∫ s in Set.Ioi (0 : ℝ), integrand t (n + 1) (-1 + (s : ℂ) * dirUp) * dirUp)
      = (1 / 2 : ℂ) * ∫ s in Set.Ioi (0 : ℝ), OMA.P_mo_232186.Lray dirUp t (n + 1) s := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hneg : -(-1 + (s : ℂ) * dirUp) = 1 - (s : ℂ) * dirUp := by ring
    have hne : 1 - (s : ℂ) * dirUp ≠ 0 :=
      Complex.slitPlane_ne_zero (OMA.P_mo_232186.ray_mem_slitPlane_both (Or.inl rfl) hs.le)
    simp only [integrand, OMA.P_mo_232186.Lray, hneg, OMA.P_mo_232186.log_cpow_half hne]
    ring
  have hdn : (∫ s in Set.Ioi (0 : ℝ), integrand t (n + 1) (-1 + (s : ℂ) * dirDown) * dirDown)
      = (1 / 2 : ℂ) * ∫ s in Set.Ioi (0 : ℝ), OMA.P_mo_232186.Lray dirDown t (n + 1) s := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hneg : -(-1 + (s : ℂ) * dirDown) = 1 - (s : ℂ) * dirDown := by ring
    have hne : 1 - (s : ℂ) * dirDown ≠ 0 :=
      Complex.slitPlane_ne_zero (OMA.P_mo_232186.ray_mem_slitPlane_both (Or.inr rfl) hs.le)
    simp only [integrand, OMA.P_mo_232186.Lray, hneg, OMA.P_mo_232186.log_cpow_half hne]
    ring
  rw [hup, hdn, ← mul_sub, OMA.P_mo_232186.L_contour_eq ht n]
  simp only [Nat.add_sub_cancel]
  ring
