import OMAStatements.S_arxiv_2404_01544

open MeasureTheory Set Filter
open scoped ContDiff ENNReal FourierTransform Laplacian LineDeriv Topology RealInnerProductSpace

/- The test function scaling follows Khaldi, Arioui, and Hakem (arXiv:2404.01544, §4).
   For noninteger powers, the exterior kernel of a compact bump supplies the weight
   needed to control the tails of finite sums of dilated bumps. -/

namespace OMA.P_arxiv_2404_01544

open OMA.S_arxiv_2404_01544
open scoped Classical

noncomputable section

variable {n : ℕ}

private theorem norm_phase (x y : Space n) : ‖phase x y‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

private theorem phase_smul (r : ℝ) (x ξ : Space n) : phase (r • x) ξ = phase x (r • ξ) := by
  simp [phase, real_inner_smul_left, real_inner_smul_right]

private theorem fourier_real (f : Space n → ℝ) (ξ : Space n) :
    spatialFourier f ξ = 𝓕 (fun x ↦ (f x : ℂ)) ξ := by
  rw [Real.fourier_eq', spatialFourier]
  congr with x
  simp [phase, mul_neg, neg_mul, mul_comm, smul_eq_mul]

private theorem fourierInv_phase (g : Space n → ℂ) (x : Space n) :
    𝓕⁻ g x = ∫ ξ, g ξ * phase x ξ := by
  rw [Real.fourierInv_eq']
  congr with ξ
  rw [smul_eq_mul, mul_comm]
  simp [phase, real_inner_comm x ξ]

private def symbol (ξ : Space n) : ℝ := ‖ξ‖ ^ 2

private theorem symbol_nonneg (ξ : Space n) : 0 ≤ symbol ξ := by
  simp [symbol]

private theorem symbol_cont : Continuous (@symbol n) := by
  unfold symbol
  fun_prop

private def multiplier (a : ℝ) (f : Space n → ℂ) (x : Space n) : ℂ :=
  𝓕⁻ (fun ξ ↦ (symbol ξ ^ a : ℝ) * f ξ) x

private theorem frac_eq_multiplier (a : ℝ) (f : Space n → ℝ) (x : Space n) :
    fractionalLaplacian a f x =
      (2 * Real.pi) ^ (2 * a) * (multiplier a (fun ξ ↦ spatialFourier f ξ) x).re := by
  rw [fractionalLaplacian, multiplier, fourierInv_phase]
  have h (ξ : Space n) : (2 * Real.pi * ‖ξ‖) ^ (2 * a) =
      (2 * Real.pi) ^ (2 * a) * symbol ξ ^ a := by
    rw [Real.mul_rpow (by positivity) (norm_nonneg _), symbol,
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  simp_rw [h, Complex.ofReal_mul, mul_assoc, integral_const_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private def realSchwartz (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : SchwartzMap (Space n) ℂ :=
  (hc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)

private theorem realSchwartz_apply {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : Space n) : realSchwartz f hf hc x = (f x : ℂ) := rfl

private theorem integrable_symbol_mul (g : SchwartzMap (Space n) ℂ) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun ξ ↦ (symbol ξ ^ a : ℝ) * (g ξ)) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * a)
  refine ((g.integrable_pow_mul volume k).add g.integrable.norm).mono'
    ((Complex.continuous_ofReal.comp (symbol_cont.rpow_const (fun _ ↦ Or.inr ha))).mul
      g.continuous).aestronglyMeasurable ?_
  filter_upwards with ξ
  have he : symbol ξ ^ a = ‖ξ‖ ^ (2 * a) := by
    rw [symbol, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (symbol_nonneg _) _), he]
  change ‖ξ‖ ^ (2 * a) * ‖g ξ‖ ≤ ‖ξ‖ ^ k * ‖g ξ‖ + ‖g ξ‖
  by_cases hx : 1 ≤ ‖ξ‖
  · have hh := Real.rpow_le_rpow_of_exponent_le hx hk
    rw [Real.rpow_natCast] at hh
    exact (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))
  · have hh := Real.rpow_le_one (norm_nonneg ξ) (le_of_not_ge hx) (by positivity : 0 ≤ 2 * a)
    exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans (le_add_of_nonneg_left (by positivity))

private theorem norm_multiplier_le (g : SchwartzMap (Space n) ℂ) (a : ℝ) (x : Space n) :
    ‖multiplier a g x‖ ≤ ∫ ξ, ‖(symbol ξ ^ a : ℝ) * (g ξ)‖ := by
  rw [multiplier, fourierInv_phase]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp [norm_phase]

private def schwartzLap (g : SchwartzMap (Space n) ℂ) : SchwartzMap (Space n) ℂ :=
  (-(2 * Real.pi) ^ 2)⁻¹ • (Δ g)

private theorem schwartzLap_eq (g : SchwartzMap (Space n) ℂ) :
    schwartzLap g = SchwartzMap.fourierMultiplierCLM ℂ symbol g := by
  unfold schwartzLap symbol
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, smul_smul, inv_mul_cancel₀, one_smul]
  exact neg_ne_zero.mpr (pow_ne_zero _ (by positivity))

private theorem schwartzLap_support (g : SchwartzMap (Space n) ℂ) :
    tsupport (schwartzLap g) ⊆ tsupport g := by
  rw [schwartzLap, SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ (Space n))]
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  apply hx
  simp only [smul_apply, sum_apply]
  suffices ∀ i : Fin (Module.finrank ℝ (Space n)),
      (∂_{stdOrthonormalBasis ℝ (Space n) i} (∂_{stdOrthonormalBasis ℝ (Space n) i} g)) x = 0 by
    simp [this]
  intro i
  apply image_eq_zero_of_notMem_tsupport
  exact fun h ↦ hn ((SchwartzMap.tsupport_lineDerivOp_subset _ _)
    ((SchwartzMap.tsupport_lineDerivOp_subset _ _) h))

private theorem fourier_schwartzLap (g : SchwartzMap (Space n) ℂ) (ξ : Space n) :
    (𝓕 (schwartzLap g)) ξ = (symbol ξ : ℂ) * (𝓕 g) ξ := by
  rw [schwartzLap_eq, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
  rw [SchwartzMap.smulLeftCLM_apply (by unfold symbol; fun_prop)]
  simp [Complex.real_smul]

private theorem fourier_iterate_lap (g : SchwartzMap (Space n) ℂ) (k : ℕ) (ξ : Space n) :
    (𝓕 ((schwartzLap^[k]) g)) ξ = (symbol ξ : ℂ) ^ k * (𝓕 g) ξ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', fourier_schwartzLap, ih, pow_succ', mul_assoc]

private theorem lap_iterate_support (g : SchwartzMap (Space n) ℂ) (k : ℕ) :
    tsupport ((schwartzLap^[k]) g) ⊆ tsupport g := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (schwartzLap_support _).trans ih

private theorem multiplier_nat (g : SchwartzMap (Space n) ℂ) (k : ℕ) (x : Space n) :
    multiplier k (𝓕 g : SchwartzMap (Space n) ℂ) x = (schwartzLap^[k]) g x := by
  have he : (fun ξ ↦ (symbol ξ ^ (k : ℝ) : ℝ) * (𝓕 g : SchwartzMap (Space n) ℂ) ξ) =
      (𝓕 ((schwartzLap^[k]) g) : SchwartzMap (Space n) ℂ) := by
    funext ξ
    simp [Real.rpow_natCast, fourier_iterate_lap]
  rw [multiplier, he, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]


/- The Mellin transform of the exponential Taylor remainder gives the positive
   power of the Fourier symbol. The polynomial terms vanish outside the support. -/

private def expRemainder (k : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-t) - ∑ j ∈ Finset.range (k + 1), (-t) ^ j / (j.factorial : ℝ)

private theorem expRemainder_zero (k : ℕ) : expRemainder k 0 = 0 := by
  simp [expRemainder, Finset.sum_range_succ', zero_pow]

private theorem expRemainder_taylor (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ c ∈ Ioo (0 : ℝ) t, expRemainder k t =
      (-1) ^ (k + 1) * (Real.exp (-c) * t ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
  let f : ℝ → ℝ := fun s ↦ Real.exp ((-1 : ℝ) * s)
  have he (j : ℕ) : iteratedDeriv j f = fun s ↦ (-1) ^ j * Real.exp ((-1 : ℝ) * s) :=
    iteratedDeriv_exp_const_mul j (-1)
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have hd : UniqueDiffOn ℝ (uIcc 0 t) := uniqueDiffOn_uIcc ht.ne
  have h0 : (0 : ℝ) ∈ uIcc 0 t := left_mem_uIcc
  have he' (j : ℕ) : iteratedDerivWithin j f (uIcc 0 t) 0 = (-1) ^ j := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv hd (hf.of_le (by exact_mod_cast le_top)).contDiffAt h0,
      ← iteratedDeriv_eq_iteratedFDeriv, he]
    simp
  have hpoly :
      taylorWithinEval f k (uIcc 0 t) 0 t =
        ∑ j ∈ Finset.range (k + 1), (-t) ^ j / (j.factorial : ℝ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro j hj
    rw [he']
    rw [sub_zero, smul_eq_mul, ← neg_one_mul t, mul_pow, div_eq_mul_inv]
    ring
  obtain ⟨c, hc, h⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv ht.ne (f := f) (n := k)
      (hf.of_le (by exact_mod_cast le_top)).contDiffOn
  rw [uIoo_of_lt ht] at hc
  refine ⟨c, hc, ?_⟩
  rw [hpoly, he] at h
  unfold expRemainder
  simpa only [f, neg_one_mul, sub_zero, mul_assoc, ← div_eq_mul_inv, mul_div_assoc] using h

private def halfLine : Measure ℝ := volume.restrict (Ioi 0)

private instance : SigmaFinite halfLine := by unfold halfLine; infer_instance

private def mellinRemainder (a : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  t ^ (-a - 1) * expRemainder k t

private theorem mellin_integrable {a : ℝ} {k : ℕ} (hka : (k : ℝ) < a)
    (hak : a < k + 1) : Integrable (mellinRemainder a k) halfLine := by
  have hm : Measurable (mellinRemainder a k) := by
    unfold mellinRemainder expRemainder
    fun_prop
  have hnear : IntegrableOn (mellinRemainder a k) (Ioo 0 1) := by
    have hg : IntegrableOn (fun t : ℝ ↦ t ^ ((k : ℝ) - a)) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    refine hg.mono' hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioo).2 ?_)
    filter_upwards with t ht
    have ht0 : 0 < t := ht.1
    obtain ⟨c, hc, hr⟩ := expRemainder_taylor k ht0
    have hbound : |expRemainder k t| ≤ t ^ (k + 1) := by
      rw [hr, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
      apply (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos (k + 1))).trans
      exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by linarith [hc.1]))
    rw [Real.norm_eq_abs, mellinRemainder, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    refine (mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg ht.1.le _)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_add ht.1]
    push_cast
    ring_nf
  have hfar : IntegrableOn (mellinRemainder a k) (Ioi 1) := by
    have hg : IntegrableOn (fun t : ℝ ↦ ((k : ℝ) + 2) * t ^ ((k : ℝ) - a - 1)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
    refine hg.mono' hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 ?_)
    filter_upwards with t ht
    have ht' : 1 ≤ t := (show 1 < t from ht).le
    have ht0 : 0 < t := zero_lt_one.trans_le ht'
    have hsum : |∑ j ∈ Finset.range (k + 1), (-t) ^ j / (j.factorial : ℝ)| ≤
        (k + 1 : ℝ) * t ^ k := by
      calc
        _ ≤ ∑ j ∈ Finset.range (k + 1), |(-t) ^ j / (j.factorial : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range (k + 1), t ^ k := by
          apply Finset.sum_le_sum
          intro j hj
          rw [abs_div, abs_pow, abs_neg, abs_of_nonneg ht0.le, abs_of_nonneg (by positivity)]
          apply (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos j)).trans
          exact pow_le_pow_right₀ ht' (by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        _ = _ := by simp
    have he : |Real.exp (-t)| ≤ t ^ k := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact (Real.exp_le_one_iff.mpr (by linarith)).trans (one_le_pow₀ ht')
    rw [Real.norm_eq_abs, mellinRemainder, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
    calc
      _ ≤ t ^ (-a - 1) * (t ^ k + (k + 1 : ℝ) * t ^ k) := by
        gcongr
        exact (abs_sub _ _).trans (add_le_add he hsum)
      _ = _ := by
        rw [show (k : ℝ) - a - 1 = -a - 1 + (k : ℝ) by ring,
          Real.rpow_add ht0, Real.rpow_natCast]
        ring
  change IntegrableOn _ (Ioi (0 : ℝ))
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  have hn : IntegrableOn (mellinRemainder a k) (Ioc (0 : ℝ) 1) := by
    simpa only [IntegrableOn, restrict_Ioo_eq_restrict_Ioc] using hnear
  exact hn.union hfar

private theorem mellin_ne_zero {a : ℝ} {k : ℕ} (hka : (k : ℝ) < a) (hak : a < k + 1) :
    (∫ t, mellinRemainder a k t ∂halfLine) ≠ 0 := by
  let g : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ (k + 1) * mellinRemainder a k t
  have hg (t : ℝ) (ht : 0 < t) : 0 < g t := by
    obtain ⟨c, hc, hr⟩ := expRemainder_taylor k ht
    dsimp [g, mellinRemainder]
    rw [hr, mul_left_comm, ← mul_assoc ((-1 : ℝ) ^ (k + 1)), ← mul_pow]
    norm_num
    positivity
  have hpos : 0 < ∫ t, g t ∂halfLine := by
    have hs : ∀ᵐ t ∂halfLine, 0 < g t :=
      (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hg)
    apply (integral_pos_iff_support_of_nonneg_ae (hs.mono fun _ h ↦ h.le)
      ((mellin_integrable hka hak).const_mul _)).2
    have hvol : halfLine (Ioo 0 1) ≠ 0 := by
      rw [halfLine, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self,
        Real.volume_Ioo]
      norm_num
    exact (pos_iff_ne_zero.mpr hvol).trans_le (measure_mono fun t ht ↦
      (hg t ht.1).ne')
  dsimp [g] at hpos
  rw [integral_const_mul] at hpos
  exact right_ne_zero_of_mul (ne_of_gt hpos)

private def dilationRemainder (a : ℝ) (k : ℕ) (r t : ℝ) : ℝ :=
  t ^ (-a - 1) * expRemainder k (t * r)

private theorem dilationRemainder_eq (a : ℝ) (k : ℕ) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    dilationRemainder a k r t = r ^ (a + 1) * mellinRemainder a k (t * r) := by
  rw [dilationRemainder, mellinRemainder, Real.mul_rpow ht.le hr.le]
  have hh : r ^ (a + 1) * r ^ (-a - 1) = 1 := by
    rw [← Real.rpow_add hr, show a + 1 + (-a - 1) = 0 by ring, Real.rpow_zero]
  calc
    _ = (r ^ (a + 1) * r ^ (-a - 1)) * (t ^ (-a - 1) * expRemainder k (t * r)) := by
      rw [hh, one_mul]
    _ = _ := by ring

private theorem dilationRemainder_integrable {a : ℝ} {k : ℕ} (hka : (k : ℝ) < a)
    (hak : a < k + 1) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (dilationRemainder a k r) halfLine := by
  rcases hr.eq_or_lt with rfl | hr
  · have he : dilationRemainder a k 0 = 0 := by
      funext t
      simp [dilationRemainder, expRemainder_zero]
    rw [he]
    exact integrable_zero _ _ _
  have h : IntegrableOn (fun t ↦ mellinRemainder a k (t * r)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_right_iff _ _ hr, zero_mul]
    exact mellin_integrable hka hak
  exact IntegrableOn.congr_fun (h.const_mul (r ^ (a + 1))) (fun _ ht ↦ (dilationRemainder_eq a k hr ht).symm)
    measurableSet_Ioi

private theorem dilationRemainder_integral (a : ℝ) (k : ℕ) (ha : 0 < a) {r : ℝ}
    (hr : 0 ≤ r) :
    ∫ t, dilationRemainder a k r t ∂halfLine =
      r ^ a * ∫ t, mellinRemainder a k t ∂halfLine := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [dilationRemainder, expRemainder_zero, Real.zero_rpow ha.ne']
  change (∫ t in Ioi (0 : ℝ), _) = _
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ ht ↦ dilationRemainder_eq a k hr ht),
    integral_const_mul, integral_comp_mul_right_Ioi _ 0 hr, zero_mul, smul_eq_mul,
    ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hr]
  ring_nf
  rfl

private theorem dilationRemainder_integral_abs (a : ℝ) (k : ℕ) (ha : 0 < a) {r : ℝ}
    (hr : 0 ≤ r) :
    ∫ t, |dilationRemainder a k r t| ∂halfLine =
      r ^ a * ∫ t, |mellinRemainder a k t| ∂halfLine := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [dilationRemainder, expRemainder_zero, Real.zero_rpow ha.ne']
  change (∫ t in Ioi (0 : ℝ), _) = _
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t ↦
    r ^ (a + 1) * |mellinRemainder a k (t * r)|)]
  · rw [integral_const_mul, integral_comp_mul_right_Ioi
      (fun z ↦ |mellinRemainder a k z|) 0 hr, zero_mul, smul_eq_mul,
      ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hr]
    ring_nf
    rfl
  · intro t ht
    change |dilationRemainder a k r t| = _
    rw [dilationRemainder_eq a k hr ht, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)]


private def heatFrequency (t : ℝ) (ξ : Space n) : ℝ := Real.exp (-t * symbol ξ)

private def heatKernel (t : ℝ) (x : Space n) : ℝ :=
  (Real.pi / t) ^ ((n : ℝ) / 2) * Real.exp (-(Real.pi ^ 2) * symbol x / t)

private theorem fourier_heat_phase {t : ℝ} (ht : 0 < t) (x y : Space n) :
    𝓕 (fun ξ ↦ (heatFrequency t ξ : ℂ) * phase x ξ) y = (heatKernel t (x - y) : ℂ) := by
  have he (ξ : Space n) : (heatFrequency t ξ : ℂ) * phase x ξ =
      Complex.exp (-(t : ℂ) * (‖ξ‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * inner ℝ x ξ) := by
    simp only [heatFrequency, symbol, phase, Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat, ← Complex.exp_add]
    congr 1
    ring
  simp_rw [he, fourier_gaussian_innerProductSpace' (show 0 < (t : ℂ).re from ht)]
  rw [heatKernel, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_cpow (by positivity)]
  simp [symbol, Complex.ofReal_div, Complex.ofReal_pow, Space]

private theorem integral_fourier_heat (g : SchwartzMap (Space n) ℂ) {t : ℝ} (ht : 0 < t)
    (x : Space n) :
    (∫ ξ, ((heatFrequency t ξ : ℂ) * (𝓕 g : SchwartzMap (Space n) ℂ) ξ) * phase x ξ) =
      ∫ y, (heatKernel t (x - y) : ℂ) * g y := by
  let G : Space n → ℂ := fun ξ ↦ (heatFrequency t ξ : ℂ) * phase x ξ
  have hG : Integrable G := by
    have H := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Space n)
      (show 0 < (t : ℂ).re from ht) 0 (0 : Space n)
    refine H.norm.mono' (by unfold G heatFrequency phase symbol; fun_prop) ?_
    filter_upwards with ξ
    simp [G, norm_phase, heatFrequency, symbol, Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_pow]
  have hg : Integrable (g : Space n → ℂ) volume := g.integrable
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Space n))
    Real.continuous_fourierChar (by
      change Continuous (fun p : Space n × Space n ↦ inner ℝ p.1 p.2)
      fun_prop) hg hG
  have hflip : (innerₗ (Space n)).flip = innerₗ (Space n) := by
    ext x y
    change inner ℝ y x = inner ℝ x y
    exact real_inner_comm x y
  rw [hflip] at h
  change (∫ ξ, 𝓕 (g : Space n → ℂ) ξ • G ξ) = ∫ y, g y • 𝓕 G y at h
  simp only [smul_eq_mul, G, fourier_heat_phase ht] at h
  have hc (z : Space n) : (𝓕 g : SchwartzMap (Space n) ℂ) z = 𝓕 (g : Space n → ℂ) z := rfl
  simp_rw [hc]
  convert h using 2 <;> (congr with z; ring)

private theorem integral_fourier_poly (g : SchwartzMap (Space n) ℂ) (k : ℕ) (t : ℝ)
    (x : Space n) (hx : x ∉ tsupport g) :
    (∫ ξ, (↑(∑ j ∈ Finset.range (k + 1), (- (t * symbol ξ)) ^ j / (j.factorial : ℝ)) : ℂ) *
      (𝓕 g : SchwartzMap (Space n) ℂ) ξ * phase x ξ) = 0 := by
  simp only [Complex.ofReal_sum, Finset.sum_mul]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro j hj
    have h (ξ : Space n) :
        (↑((-(t * symbol ξ)) ^ j / (j.factorial : ℝ)) : ℂ) *
            (𝓕 g : SchwartzMap (Space n) ℂ) ξ * phase x ξ =
          (↑(((-t) ^ j / (j.factorial : ℝ))) : ℂ) *
            (((symbol ξ : ℂ) ^ j * (𝓕 g : SchwartzMap (Space n) ℂ) ξ) * phase x ξ) := by
      push_cast
      rw [← neg_mul, mul_pow]
      ring
    simp_rw [h, integral_const_mul]
    rw [← show multiplier j (𝓕 g : SchwartzMap (Space n) ℂ) x =
      ∫ ξ, (symbol ξ : ℂ) ^ j * (𝓕 g : SchwartzMap (Space n) ℂ) ξ * phase x ξ by
        simp [multiplier, fourierInv_phase, Real.rpow_natCast], multiplier_nat,
      image_eq_zero_of_notMem_tsupport (fun h ↦ hx (lap_iterate_support g j h)), mul_zero]
  · intro j hj
    have h (ξ : Space n) :
        (↑((-(t * symbol ξ)) ^ j / (j.factorial : ℝ)) : ℂ) *
            (𝓕 g : SchwartzMap (Space n) ℂ) ξ * phase x ξ =
          (↑(((-t) ^ j / (j.factorial : ℝ))) : ℂ) *
            (((symbol ξ : ℂ) ^ j * (𝓕 g : SchwartzMap (Space n) ℂ) ξ) * phase x ξ) := by
      push_cast
      rw [← neg_mul, mul_pow]
      ring
    simp_rw [h]
    have hi := integrable_symbol_mul (𝓕 g) (show (0 : ℝ) ≤ j by positivity)
    simp only [Real.rpow_natCast, Complex.ofReal_pow] at hi
    exact (hi.mul_bdd (by unfold phase; fun_prop) (c := 1)
      (Eventually.of_forall fun ξ ↦ (norm_phase x ξ).le)).const_mul _

set_option maxHeartbeats 1600000 in
private theorem mellin_fourier_heat (g : SchwartzMap (Space n) ℂ)
    {a : ℝ} {k : ℕ} (hka : (k : ℝ) < a) (hak : a < k + 1)
    (x : Space n) (hx : x ∉ tsupport g) :
    (↑(∫ t, mellinRemainder a k t ∂halfLine) : ℂ) *
      multiplier a (𝓕 g : SchwartzMap (Space n) ℂ) x =
      ∫ t, (t ^ (-a - 1) : ℝ) * (∫ y, (heatKernel t (x - y) : ℂ) * g y) ∂halfLine := by
  have ha : 0 < a := lt_of_le_of_lt (by positivity) hka
  let G : ℝ → Space n → ℂ := fun t ξ ↦
    (dilationRemainder a k (symbol ξ) t : ℂ) * ((𝓕 g : SchwartzMap (Space n) ℂ) ξ * phase x ξ)
  have hm : Measurable (Function.uncurry G) := by
    unfold G dilationRemainder expRemainder symbol phase Function.uncurry
    fun_prop
  have hi : Integrable (Function.uncurry G) (halfLine.prod volume) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).2
    constructor
    · apply Eventually.of_forall
      intro ξ
      change Integrable (fun t ↦ (dilationRemainder a k (symbol ξ) t : ℂ) *
        ((𝓕 g : SchwartzMap (Space n) ℂ) ξ * phase x ξ)) halfLine
      exact ((dilationRemainder_integrable hka hak (symbol_nonneg ξ)).ofReal).mul_const _
    · have hnorm (ξ : Space n) : ∫ t, ‖G t ξ‖ ∂halfLine =
          ‖(symbol ξ ^ a : ℝ) * (𝓕 g : SchwartzMap (Space n) ℂ) ξ‖ *
            ∫ t, |mellinRemainder a k t| ∂halfLine := by
        simp only [G, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
        rw [integral_mul_const, dilationRemainder_integral_abs a k ha (symbol_nonneg ξ),
          abs_of_nonneg (Real.rpow_nonneg (symbol_nonneg ξ) _)]
        ring
      change Integrable (fun ξ ↦ ∫ t, ‖G t ξ‖ ∂halfLine) volume
      simp_rw [hnorm]
      exact (integrable_symbol_mul (𝓕 g) ha.le).norm.mul_const _
  have hor (ξ : Space n) : ∫ t, G t ξ ∂halfLine =
      (↑(∫ t, mellinRemainder a k t ∂halfLine) : ℂ) *
        (((symbol ξ ^ a : ℝ) : ℂ) * (𝓕 g : SchwartzMap (Space n) ℂ) ξ * phase x ξ) := by
    dsimp only [G]
    rw [integral_mul_const, integral_complex_ofReal, dilationRemainder_integral a k ha (symbol_nonneg ξ)]
    push_cast
    ring
  rw [multiplier, fourierInv_phase, ← integral_const_mul]
  simp_rw [← hor]
  rw [← integral_integral_swap hi]
  apply integral_congr_ae
  refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
  filter_upwards with t ht
  have ht0 : 0 < t := ht
  let A : Space n → ℂ := fun ξ ↦
    (heatFrequency t ξ : ℂ) * (𝓕 g : SchwartzMap (Space n) ℂ) ξ * phase x ξ
  let B : Space n → ℂ := fun ξ ↦
    (↑(∑ j ∈ Finset.range (k + 1), (- (t * symbol ξ)) ^ j / (j.factorial : ℝ)) : ℂ) *
      (𝓕 g : SchwartzMap (Space n) ℂ) ξ * phase x ξ
  have H (ξ : Space n) : ‖(heatFrequency t ξ : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, heatFrequency, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht0.le)
      (symbol_nonneg ξ))
  have hA : Integrable A := by
    exact (((𝓕 g : SchwartzMap (Space n) ℂ).integrable.bdd_mul
      (by unfold heatFrequency symbol; fun_prop) (c := 1) (Eventually.of_forall H)).mul_bdd
      (by unfold phase; fun_prop) (c := 1) (Eventually.of_forall fun ξ ↦ (norm_phase x ξ).le))
  have hB : Integrable B := by
    unfold B
    simp only [Complex.ofReal_sum, Finset.sum_mul]
    apply integrable_finsetSum
    intro j hj
    have h (ξ : Space n) :
        (↑((-(t * symbol ξ)) ^ j / (j.factorial : ℝ)) : ℂ) *
            (𝓕 g : SchwartzMap (Space n) ℂ) ξ * phase x ξ =
          (↑(((-t) ^ j / (j.factorial : ℝ))) : ℂ) *
            (((symbol ξ : ℂ) ^ j * (𝓕 g : SchwartzMap (Space n) ℂ) ξ) * phase x ξ) := by
      push_cast
      rw [← neg_mul, mul_pow]
      ring
    simp_rw [h]
    have hi := integrable_symbol_mul (𝓕 g) (show (0 : ℝ) ≤ j by positivity)
    simp only [Real.rpow_natCast, Complex.ofReal_pow] at hi
    exact (hi.mul_bdd (by unfold phase; fun_prop) (c := 1)
      (Eventually.of_forall fun ξ ↦ (norm_phase x ξ).le)).const_mul _
  calc
    (∫ ξ, G t ξ) = ∫ ξ, (t ^ (-a - 1) : ℝ) * (A ξ - B ξ) := by
      apply integral_congr_ae
      filter_upwards with ξ
      simp only [G, dilationRemainder, expRemainder, A, B, heatFrequency, Complex.ofReal_mul,
        Complex.ofReal_sub, mul_assoc, sub_mul, neg_mul]
    _ = _ := by
      rw [integral_const_mul, integral_sub hA hB, integral_fourier_heat g ht0 x,
        integral_fourier_poly g k t x hx, sub_zero]

private def heatMoment (a : ℝ) (x : Space n) (t : ℝ) : ℝ := t ^ (-a - 1) * heatKernel t x

private def heatConstant (n : ℕ) (a : ℝ) : ℝ :=
  Real.pi ^ ((n : ℝ) / 2) * (Real.pi ^ 2) ^ (-(a + (n : ℝ) / 2)) *
    Real.Gamma (a + (n : ℝ) / 2)

private theorem heatConstant_pos (ha : 0 < a) : 0 < heatConstant n a := by
  unfold heatConstant
  exact mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))

private theorem heatMoment_subst (a : ℝ) (x : Space n) {t : ℝ} (ht : 0 < t) :
    heatMoment a x t =
      Real.pi ^ ((n : ℝ) / 2) * (t ^ (-2 : ℝ) *
        ((t ^ (-1 : ℝ)) ^ (a + (n : ℝ) / 2 - 1) *
          Real.exp (-(Real.pi ^ 2 * symbol x) * t ^ (-1 : ℝ)))) := by
  unfold heatMoment heatKernel
  rw [Real.div_rpow Real.pi_nonneg ht.le, ← Real.rpow_mul ht.le, Real.rpow_neg_one]
  rw [show -(Real.pi ^ 2) * symbol x / t = -(Real.pi ^ 2 * symbol x) * t⁻¹ by ring]
  rw [div_eq_mul_inv, ← Real.rpow_neg ht.le]
  simp only [← mul_assoc]
  rw [mul_comm (t ^ (-a - 1)) (Real.pi ^ ((n : ℝ) / 2)),
    mul_assoc (Real.pi ^ ((n : ℝ) / 2)), ← Real.rpow_add ht]
  rw [mul_assoc (Real.pi ^ ((n : ℝ) / 2)) (t ^ (-2 : ℝ)), ← Real.rpow_add ht]
  ring_nf

private theorem heatMoment_integrable {a : ℝ} (ha : 0 < a) {x : Space n} (hx : x ≠ 0) :
    Integrable (heatMoment a x) halfLine := by
  have hb : 0 < Real.pi ^ 2 * symbol x := by unfold symbol; positivity
  have hs : -1 < a + (n : ℝ) / 2 - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  let g : ℝ → ℝ := fun t ↦ t ^ (a + (n : ℝ) / 2 - 1) * Real.exp (-(Real.pi ^ 2 * symbol x) * t)
  have hg : IntegrableOn g (Ioi 0) := by
    simpa [g] using integrableOn_rpow_mul_exp_neg_mul_rpow hs (p := 1) one_pos hb
  have hi := (integrableOn_Ioi_comp_rpow_iff' g (show (-1 : ℝ) ≠ 0 by norm_num)).2 hg
  refine IntegrableOn.congr_fun (hi.const_mul (Real.pi ^ ((n : ℝ) / 2))) ?_ measurableSet_Ioi
  intro t ht
  rw [heatMoment_subst a x ht]
  simp only [g, smul_eq_mul, show (-1 : ℝ) - 1 = -2 by norm_num]

private theorem heatMoment_integral {a : ℝ} (ha : 0 < a) {x : Space n} (hx : x ≠ 0) :
    ∫ t, heatMoment a x t ∂halfLine =
      heatConstant n a * ‖x‖ ^ (-((n : ℝ) + 2 * a)) := by
  have hb : 0 < Real.pi ^ 2 * symbol x := by unfold symbol; positivity
  have hs : -1 < a + (n : ℝ) / 2 - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  let g : ℝ → ℝ := fun t ↦ t ^ (a + (n : ℝ) / 2 - 1) * Real.exp (-(Real.pi ^ 2 * symbol x) * t)
  have hsub :
      ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℝ) * g (t ^ (-1 : ℝ)) = ∫ t in Ioi (0 : ℝ), g t := by
    simpa only [smul_eq_mul, abs_neg, abs_one, one_mul, show (-1 : ℝ) - 1 = -2 by norm_num] using integral_comp_rpow_Ioi g (show (-1 : ℝ) ≠ 0 by norm_num)
  change (∫ t in Ioi (0 : ℝ), heatMoment a x t) = _
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ ht ↦ heatMoment_subst a x ht),
    integral_const_mul, hsub]
  have hg :
      ∫ t in Ioi (0 : ℝ), g t =
      (Real.pi ^ 2 * symbol x) ^ (-(a + (n : ℝ) / 2)) * Real.Gamma (a + (n : ℝ) / 2) := by
    have H := integral_rpow_mul_exp_neg_mul_rpow (p := 1) one_pos hs hb
    convert H using 1 <;> simp [g]
  have hsym : symbol x ^ (-(a + (n : ℝ) / 2)) = ‖x‖ ^ (-((n : ℝ) + 2 * a)) := by
    rw [symbol, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    push_cast
    ring_nf
  rw [hg, Real.mul_rpow (show 0 ≤ Real.pi ^ 2 by positivity) (symbol_nonneg x), hsym, heatConstant]
  ring

private theorem heat_integral_exterior (g : SchwartzMap (Space n) ℂ) {a : ℝ} (ha : 0 < a)
    (hg : tsupport g ⊆ Metric.closedBall 0 2) {x : Space n} (hx : 4 ≤ ‖x‖) :
    (∫ t, (t ^ (-a - 1) : ℝ) * (∫ y, (heatKernel t (x - y) : ℂ) * g y) ∂halfLine) =
      (heatConstant n a : ℂ) * ∫ y, (‖x - y‖ ^ (-((n : ℝ) + 2 * a)) : ℝ) * g y := by
  let G : ℝ → Space n → ℂ := fun t y ↦ (heatMoment a (x - y) t : ℂ) * g y
  have hm : Measurable (Function.uncurry G) := by
    unfold G heatMoment heatKernel symbol Function.uncurry
    exact (by fun_prop : Measurable (fun z : ℝ × Space n ↦
      ((z.1 ^ (-a - 1) * ((Real.pi / z.1) ^ ((n : ℝ) / 2) *
        Real.exp (-(Real.pi ^ 2) * ‖x - z.2‖ ^ 2 / z.1)) : ℝ) : ℂ))).mul
      (g.continuous.measurable.comp measurable_snd)
  have hdist (y : Space n) (hy : g y ≠ 0) : 1 ≤ ‖x - y‖ := by
    have hyn := hg (subset_tsupport _ hy)
    rw [Metric.mem_closedBall, dist_zero_right] at hyn
    have hn := norm_sub_norm_le x y
    linarith
  have hint (y : Space n) : Integrable (fun t ↦ G t y) halfLine := by
    by_cases hy : g y = 0
    · simp [G, hy]
    exact ((heatMoment_integrable ha (norm_pos_iff.mp
      (zero_lt_one.trans_le (hdist y hy)))).ofReal).mul_const _
  have hnG (y : Space n) :
      ∫ t, ‖G t y‖ ∂halfLine =
        heatConstant n a * ‖x - y‖ ^ (-((n : ℝ) + 2 * a)) * ‖g y‖ := by
    by_cases hy : g y = 0
    · simp [G, hy]
    have hne := norm_pos_iff.mp (zero_lt_one.trans_le (hdist y hy))
    change (∫ t in Ioi (0 : ℝ), ‖G t y‖) = _
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t ↦
      heatMoment a (x - y) t * ‖g y‖)]
    · rw [integral_mul_const, ← show halfLine = volume.restrict (Ioi (0 : ℝ)) from rfl,
        heatMoment_integral ha hne]
    · intro t ht
      have ht0 : 0 < t := ht
      simp only [G, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (by unfold heatMoment heatKernel; positivity)]
  have hi : Integrable (Function.uncurry G) (halfLine.prod volume) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨Eventually.of_forall hint, ?_⟩
    refine (g.integrable.norm.const_mul (heatConstant n a)).mono'
      (hm.stronglyMeasurable.norm.integral_prod_left').aestronglyMeasurable ?_
    filter_upwards with y
    change ‖∫ t, ‖G t y‖ ∂halfLine‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _)), hnG]
    by_cases hy : g y = 0
    · simp [hy]
    have hW : ‖x - y‖ ^ (-((n : ℝ) + 2 * a)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hdist y hy) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (heatConstant_pos (n := n) ha).le hW) (norm_nonneg _)
  have he (t : ℝ) : (t ^ (-a - 1) : ℝ) * (∫ y, (heatKernel t (x - y) : ℂ) * g y) =
      ∫ y, G t y := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp [G, heatMoment, Complex.ofReal_mul, mul_assoc]
  simp_rw [he]
  rw [integral_integral_swap hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  change (∫ t, (heatMoment a (x - y) t : ℂ) * g y ∂halfLine) = _
  by_cases hy : g y = 0
  · simp [hy]
  rw [integral_mul_const, integral_complex_ofReal, heatMoment_integral ha
    (norm_pos_iff.mp (zero_lt_one.trans_le (hdist y hy))), Complex.ofReal_mul, mul_assoc]

private theorem fractional_exterior {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Metric.closedBall 0 2)
    {a : ℝ} {k : ℕ} (hka : (k : ℝ) < a) (hak : a < k + 1) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x : Space n, 4 ≤ ‖x‖ →
      fractionalLaplacian a f x =
        c * ∫ y, ‖x - y‖ ^ (-((n : ℝ) + 2 * a)) * f y := by
  let g := realSchwartz f hf hc
  have ha : 0 < a := lt_of_le_of_lt (by positivity) hka
  have hg : tsupport g ⊆ Metric.closedBall 0 2 := by
    have he : tsupport g = tsupport f := by
      unfold tsupport
      congr 1
      ext y
      simp [g, Function.mem_support, realSchwartz_apply]
    rwa [he]
  have hfour : ((𝓕 g : SchwartzMap (Space n) ℂ) : Space n → ℂ) = spatialFourier f := by
    rw [SchwartzMap.fourier_coe]
    ext x
    rw [fourier_real]
    rfl
  let C := ∫ t, mellinRemainder a k t ∂halfLine
  have hC : C ≠ 0 := mellin_ne_zero hka hak
  refine ⟨(2 * Real.pi) ^ (2 * a) * (heatConstant n a / C), by
    exact mul_ne_zero (by positivity) (div_ne_zero (heatConstant_pos ha).ne' hC), ?_⟩
  intro x hx
  have hxs : x ∉ tsupport g := by
    intro hm
    have hn := hg hm
    rw [Metric.mem_closedBall, dist_zero_right] at hn
    linarith
  have he := (mellin_fourier_heat g hka hak x hxs).trans (heat_integral_exterior g ha hg hx)
  have hI : (∫ y, (‖x - y‖ ^ (-((n : ℝ) + 2 * a)) : ℝ) * g y) =
      ((∫ y, ‖x - y‖ ^ (-((n : ℝ) + 2 * a)) * f y : ℝ) : ℂ) := by
    have h (y : Space n) : g y = (f y : ℂ) := rfl
    simp only [h, ← Complex.ofReal_mul, integral_complex_ofReal]
  rw [hI, ← Complex.ofReal_mul] at he
  have her := congrArg Complex.re he
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at her
  change C * (multiplier a (𝓕 g : SchwartzMap (Space n) ℂ) x).re =
    heatConstant n a * ∫ y, ‖x - y‖ ^ (-((n : ℝ) + 2 * a)) * f y at her
  rw [frac_eq_multiplier, ← hfour]
  have hr : (multiplier a (𝓕 g : SchwartzMap (Space n) ℂ) x).re =
      heatConstant n a * (∫ y, ‖x - y‖ ^ (-((n : ℝ) + 2 * a)) * f y) / C :=
    (eq_div_iff hC).2 (by rwa [mul_comm _ C])
  rw [hr]
  ring


private theorem fourier_of_smooth {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    spatialFourier f = ((𝓕 (realSchwartz f hf hc) : SchwartzMap (Space n) ℂ) : Space n → ℂ) := by
  ext x
  rw [fourier_real]
  rfl

private theorem frac_nat {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (k : ℕ) (x : Space n) :
    fractionalLaplacian k f x = (2 * Real.pi) ^ (2 * (k : ℝ)) *
      ((schwartzLap^[k]) (realSchwartz f hf hc) x).re := by
  rw [frac_eq_multiplier, fourier_of_smooth hf hc, multiplier_nat]

private theorem frac_nat_zero {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (k : ℕ) {x : Space n} (hx : x ∉ tsupport f) : fractionalLaplacian k f x = 0 := by
  have he : tsupport (realSchwartz f hf hc) = tsupport f := by
    unfold tsupport
    congr 1
    ext y
    simp [Function.mem_support, realSchwartz_apply]
  rw [frac_nat hf hc, image_eq_zero_of_notMem_tsupport (fun h ↦
    hx (he ▸ lap_iterate_support _ k h)), Complex.zero_re, mul_zero]

private theorem frac_bounded {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (a : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |fractionalLaplacian a f x| ≤ C := by
  let g : SchwartzMap (Space n) ℂ := 𝓕 (realSchwartz f hf hc)
  let c := ∫ ξ, ‖(symbol ξ ^ a : ℝ) * g ξ‖
  refine ⟨(2 * Real.pi) ^ (2 * a) * c, mul_nonneg (by positivity)
    (integral_nonneg fun _ ↦ norm_nonneg _), ?_⟩
  intro x
  rw [frac_eq_multiplier, fourier_of_smooth hf hc, abs_mul, abs_of_nonneg (by positivity)]
  gcongr
  exact (Complex.abs_re_le_norm _).trans (norm_multiplier_le g a x)

private def dilate {E : Type*} [SMul ℝ E] (r : ℝ) (f : E → ℝ) (x : E) : ℝ := f (r⁻¹ • x)

private theorem dilate_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) : ContDiff ℝ ∞ (dilate r f) := by
  exact hf.comp (by fun_prop)

private theorem dilate_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : HasCompactSupport f) {r : ℝ} (hr : r ≠ 0) :
    HasCompactSupport (dilate r f) := by
  let e : E ≃ₜ E := Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr))
  change HasCompactSupport (f ∘ e)
  exact hf.comp_homeomorph e

private theorem fourier_dilate (f : Space n → ℝ) {r : ℝ} (hr : 0 < r) (ξ : Space n) :
    spatialFourier (dilate r f) ξ = (r ^ n : ℝ) * spatialFourier f (r • ξ) := by
  have h (x : Space n) : phase (r⁻¹ • x) (-(r • ξ)) = phase x (-ξ) := by
    rw [phase_smul, ← smul_neg, inv_smul_smul₀ hr.ne']
  unfold spatialFourier dilate
  convert Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Space n))
    (fun x ↦ (f x : ℂ) * phase x (-(r • ξ))) hr.le using 2
  · funext x; rw [h]
  · simp [Space, Complex.real_smul]

private theorem frac_dilate (f : Space n → ℝ) (a : ℝ) {r : ℝ} (hr : 0 < r) (x : Space n) :
    fractionalLaplacian a (dilate r f) x = r ^ (-2 * a) * fractionalLaplacian a f (r⁻¹ • x) := by
  let F : Space n → ℂ := fun ξ ↦ ((2 * Real.pi * ‖ξ‖) ^ (2 * a) : ℝ) *
    spatialFourier f ξ * phase (r⁻¹ • x) ξ
  have h (ξ : Space n) :
      ((2 * Real.pi * ‖ξ‖) ^ (2 * a) : ℝ) * spatialFourier (dilate r f) ξ * phase x ξ =
        (r ^ n * r ^ (-2 * a) : ℝ) * F (r • ξ) := by
    have hs : phase (r⁻¹ • x) (r • ξ) = phase x ξ := by
      rw [phase_smul, inv_smul_smul₀ hr.ne']
    have hw : (2 * Real.pi * ‖ξ‖) ^ (2 * a) =
        r ^ (-2 * a) * (2 * Real.pi * ‖r • ξ‖) ^ (2 * a) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        show 2 * Real.pi * (r * ‖ξ‖) = r * (2 * Real.pi * ‖ξ‖) by ring,
        Real.mul_rpow hr.le (by positivity), ← mul_assoc, ← Real.rpow_add hr]
      simp
    dsimp only [F]
    rw [fourier_dilate f hr, hs, hw]
    push_cast
    ring
  unfold fractionalLaplacian
  simp_rw [h, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n)) F r (hR := hr.le)]
  simp only [Space, finrank_euclideanSpace_fin, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_inv, ← mul_assoc]
  have hne : (r ^ n : ℝ) ≠ 0 := pow_ne_zero _ hr.ne'
  have h : (↑(r ^ n : ℝ) : ℂ) * ↑(r ^ (-2 * a)) * (↑(r ^ n : ℝ))⁻¹ = ↑(r ^ (-2 * a)) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      mul_comm (r ^ n) _, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem frac_const (f : Space n → ℝ) (a c : ℝ) (x : Space n) :
    fractionalLaplacian a (fun y ↦ c * f y) x = c * fractionalLaplacian a f x := by
  have h (ξ : Space n) : spatialFourier (fun y ↦ c * f y) ξ = (c : ℂ) * spatialFourier f ξ := by
    simp only [spatialFourier, Complex.ofReal_mul, mul_assoc, integral_const_mul]
  unfold fractionalLaplacian
  simp_rw [h, mul_left_comm _ (c : ℂ), mul_assoc (c : ℂ), integral_const_mul]
  simp [Complex.mul_re]

private theorem frac_add {f g : Space n → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {a : ℝ} (ha : 0 ≤ a) (x : Space n) :
    fractionalLaplacian a (fun y ↦ f y + g y) x =
      fractionalLaplacian a f x + fractionalLaplacian a g x := by
  let F : SchwartzMap (Space n) ℂ := 𝓕 (realSchwartz f hf hfc)
  let G : SchwartzMap (Space n) ℂ := 𝓕 (realSchwartz g hg hgc)
  have he : spatialFourier (fun y ↦ f y + g y) = fun ξ ↦ F ξ + G ξ := by
    have h : realSchwartz (fun y ↦ f y + g y) (hf.add hg) (hfc.add hgc) =
        realSchwartz f hf hfc + realSchwartz g hg hgc := by
      ext y
      simp [realSchwartz_apply]
    rw [fourier_of_smooth (hf.add hg) (hfc.add hgc), h, FourierTransform.fourier_add]
    rfl
  simp_rw [frac_eq_multiplier, he, fourier_of_smooth hf hfc, fourier_of_smooth hg hgc, multiplier,
    fourierInv_phase, mul_add, add_mul]
  have hint (H : SchwartzMap (Space n) ℂ) :
      Integrable (fun ξ ↦ ((symbol ξ ^ a : ℝ) * H ξ) * phase x ξ) :=
    (integrable_symbol_mul H ha).mul_bdd (by unfold phase; fun_prop) (c := 1)
      (Eventually.of_forall fun ξ ↦ (norm_phase x ξ).le)
  rw [integral_add (hint F) (hint G), Complex.add_re, mul_add]

private def weight {E : Type*} [Norm E] (m : ℝ) (x : E) : ℝ := (1 + ‖x‖) ^ (-m)

private theorem weight_pos {E : Type*} [SeminormedAddCommGroup E] (m : ℝ) (x : E) :
    0 < weight m x := by unfold weight; positivity

private theorem continuous_weight {E : Type*} [SeminormedAddCommGroup E] (m : ℝ) :
    Continuous (weight m : E → ℝ) := by
  unfold weight
  exact (continuous_const.add continuous_norm).rpow_const (fun x ↦
    Or.inl (ne_of_gt (show 0 < 1 + ‖x‖ by positivity)))

private theorem weight_integrable {m : ℝ} (hm : (n : ℝ) < m) :
    Integrable (weight m : Space n → ℝ) := by
  have hm0 : 0 ≤ m := le_trans (by positivity : 0 ≤ (n : ℝ)) hm.le
  have hi := integrable_rpow_neg_one_add_norm_sq (E := Space n) (μ := volume)
    (show (Module.finrank ℝ (Space n) : ℝ) < m by simpa [Space] using hm)
  refine hi.mono' (continuous_weight _).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (weight_pos m x), weight]
  have hx : 0 < 1 + ‖x‖ := by positivity
  have hsq : 1 + ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
  have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + ‖x‖ ^ 2) hsq
    (show -(m / 2) ≤ 0 by linarith)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le] at h
  convert h using 2 <;> norm_num <;> ring

private theorem exterior_weight_compare {a : ℝ} (ha : 0 < a) {x y : Space n}
    (hx : 4 ≤ ‖x‖) (hy : ‖y‖ ≤ 2) :
    2 ^ (-((n : ℝ) + 2 * a)) * weight ((n : ℝ) + 2 * a) x ≤
      ‖x - y‖ ^ (-((n : ℝ) + 2 * a)) ∧
    ‖x - y‖ ^ (-((n : ℝ) + 2 * a)) ≤
      3 ^ ((n : ℝ) + 2 * a) * weight ((n : ℝ) + 2 * a) x := by
  have hxpos : 0 < ‖x - y‖ := by linarith [norm_sub_norm_le x y]
  have hex : -((n : ℝ) + 2 * a) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  constructor
  · rw [weight, ← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos hxpos (by linarith [norm_sub_le x y]) hex
  · rw [weight]
    have h : (3 : ℝ) ^ ((n : ℝ) + 2 * a) =
        ((3 : ℝ)⁻¹) ^ (-((n : ℝ) + 2 * a)) := by
      rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), neg_neg]
    rw [h, ← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ hex
    linarith [norm_sub_norm_le x y]

private theorem fractional_weight_bounds {f : Space n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Metric.closedBall 0 2) (hf0 : ∀ x, 0 ≤ f x)
    (hfi : 0 < ∫ y, f y) {a : ℝ} {k : ℕ} (hka : (k : ℝ) < a) (hak : a < k + 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : Space n, 4 ≤ ‖x‖ →
      c * weight ((n : ℝ) + 2 * a) x ≤ |fractionalLaplacian a f x| ∧
      |fractionalLaplacian a f x| ≤ C * weight ((n : ℝ) + 2 * a) x := by
  obtain ⟨A, hA, h⟩ := fractional_exterior hf hc hs hka hak
  let m := (n : ℝ) + 2 * a
  refine ⟨|A| * 2 ^ (-m) * (∫ y, f y), |A| * 3 ^ m * (∫ y, f y), by positivity,
    by positivity, ?_⟩
  intro x hx
  let J : Space n → ℝ := fun y ↦ ‖x - y‖ ^ (-m) * f y
  have H (y : Space n) :
      (2 ^ (-m) * weight m x) * f y ≤ J y ∧
        J y ≤ (3 ^ m * weight m x) * f y := by
    by_cases hy : f y = 0
    · simp [J, hy]
    have hy' := hs (subset_tsupport _ hy)
    rw [Metric.mem_closedBall, dist_zero_right] at hy'
    have hh := exterior_weight_compare (lt_of_le_of_lt (by positivity) hka) hx hy'
    exact ⟨mul_le_mul_of_nonneg_right hh.1 (hf0 y), mul_le_mul_of_nonneg_right hh.2 (hf0 y)⟩
  have hJ0 (y : Space n) : 0 ≤ J y := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf0 y)
  have hif : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  have hm : Measurable J := by
    unfold J
    exact (by fun_prop : Measurable (fun y : Space n ↦ ‖x - y‖ ^ (-m))).mul hf.continuous.measurable
  have hiJ : Integrable J := (hif.const_mul _).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (hJ0 y)] using (H y).2)
  have hl := integral_mono (hif.const_mul _) hiJ (fun y ↦ (H y).1)
  have hu := integral_mono hiJ (hif.const_mul _) (fun y ↦ (H y).2)
  rw [integral_const_mul] at hl hu
  rw [h x hx, abs_mul, abs_of_nonneg (integral_nonneg hJ0)]
  change (|A| * 2 ^ (-m) * (∫ y, f y)) * weight m x ≤ |A| * (∫ y, J y) ∧
    |A| * (∫ y, J y) ≤ (|A| * 3 ^ m * (∫ y, f y)) * weight m x
  constructor
  · calc
      _ = |A| * (2 ^ (-m) * weight m x * ∫ y, f y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (abs_nonneg A)
  · calc
      _ ≤ |A| * (3 ^ m * weight m x * ∫ y, f y) := mul_le_mul_of_nonneg_left hu (abs_nonneg A)
      _ = _ := by ring


private def unitBump (E : Type*) [NormedAddCommGroup E] : ContDiffBump (0 : E) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private theorem bump_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] {x : E} (hx : ‖x‖ ≤ 1) : unitBump E x = 1 :=
  (unitBump E).one_of_mem_closedBall (by simpa [unitBump, Metric.mem_closedBall] using hx)

private theorem bump_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] {x : E} (hx : 2 ≤ ‖x‖) : unitBump E x = 0 := by
  apply (unitBump E).zero_of_le_dist
  simpa [unitBump] using hx

private theorem derivative_pow_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖iteratedFDeriv ℝ j (fun y ↦ f y ^ k) x‖ ≤ C * f x ^ (k - j) := by
  have H (i : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖iteratedFDeriv ℝ i f x‖ ≤ C * f x ^ (1 - i) := by
    rcases i with _ | i
    · exact ⟨1, zero_le_one, fun x ↦ by simp [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (h0 x)]⟩
    · let g := hc.toSchwartzMap hf
      obtain ⟨C, hC⟩ := g.decay 0 (i + 1)
      refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
      have hh := hC.2 x
      simp only [pow_zero, one_mul] at hh
      change ‖iteratedFDeriv ℝ (i + 1) f x‖ ≤ C at hh
      simpa only [show (1 : ℕ) - (i + 1) = 0 by omega, pow_zero, mul_one] using hh.trans (le_max_left C 0)
  induction k generalizing j with
  | zero =>
    refine ⟨1, zero_le_one, fun x ↦ ?_⟩
    cases j <;> simp [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_succ_const]
  | succ k ih =>
    classical
    choose A hA hAf using H
    choose B hB hBf using ih
    let C := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A i * B (j - i)
    refine ⟨C, Finset.sum_nonneg (fun i _ ↦ by have := hA i; have := hB (j - i); positivity), fun x ↦ ?_⟩
    simp_rw [pow_succ']
    refine (norm_iteratedFDeriv_mul_le hf (hf.pow k) x (by exact_mod_cast le_top)).trans ?_
    unfold C
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hex : k + 1 - j ≤ (1 - i) + (k - (j - i)) := by
      have := Finset.mem_range.mp hi
      omega
    calc
      _ ≤ (j.choose i : ℝ) * (A i * f x ^ (1 - i)) *
          (B (j - i) * f x ^ (k - (j - i))) := by
        have := h0 x
        have := hA i
        gcongr <;> first | exact hAf i x | exact hBf _ x
      _ = (j.choose i : ℝ) * A i * B (j - i) * f x ^ ((1 - i) + (k - (j - i))) := by
        rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (h0 x) (h1 x) hex)
        (by have := hA i; have := hB (j - i); positivity)

private theorem deriv_power_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) {p : ℝ} (hp : 1 < p)
    {k j : ℕ} (hkj : (k : ℝ) / p ≤ ((k - j : ℕ) : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖iteratedFDeriv ℝ j (fun y ↦ f y ^ k) x‖ ≤ C * (f x ^ k) ^ (1 / p) := by
  obtain ⟨C, hC, h⟩ := derivative_pow_bound hf hc h0 h1 k j
  refine ⟨C, hC, fun x ↦ (h x).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (h0 x)]
  rw [mul_one_div]
  exact Real.rpow_le_rpow_of_exponent_ge' (h0 x) (h1 x) (by positivity) hkj

private theorem exists_cutoff_power {p : ℝ} (hp : 1 < p) (j : ℕ) :
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) / p ≤ ((k - j : ℕ) : ℝ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h : 0 < 1 - p⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  obtain ⟨k, hk⟩ := exists_nat_ge ((j + 1 : ℝ) / (1 - p⁻¹))
  have hk' : (j + 1 : ℝ) ≤ (k : ℝ) * (1 - p⁻¹) := (div_le_iff₀ h).mp hk
  have hn : (j : ℝ) + 1 ≤ (k : ℝ) := hk'.trans
    (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))
  have hjk : j ≤ k := by exact_mod_cast (show (j : ℝ) ≤ k by linarith)
  refine ⟨k, by exact_mod_cast (show (0 : ℝ) < k by linarith [Nat.cast_nonneg (α := ℝ) j]), ?_⟩
  rw [Nat.cast_sub hjk, div_eq_mul_inv]
  linarith

private theorem iteratedFDeriv_line_bound (g : SchwartzMap (Space n) ℂ) (v x : Space n) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (⇑(∂_{v} g : SchwartzMap (Space n) ℂ)) x‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (j + 1) g x‖ := by
  have hs : ContDiff ℝ j (fderiv ℝ (g : Space n → ℂ)) :=
    (g.smooth (j + 1 : ℕ)).fderiv_right (by exact_mod_cast le_rfl)
  have he : (⇑(∂_{v} g : SchwartzMap (Space n) ℂ)) = fun y ↦ fderiv ℝ (g : Space n → ℂ) y v := by
    funext y
    exact SchwartzMap.lineDerivOp_apply_eq_fderiv v g y
  rw [he, ← norm_iteratedFDeriv_fderiv]
  exact norm_iteratedFDeriv_clm_apply_const hs.contDiffAt le_rfl

private theorem iteratedFDeriv_lap_bound (g : SchwartzMap (Space n) ℂ) (x : Space n) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (⇑(schwartzLap g)) x‖ ≤
      (|( -(2 * Real.pi) ^ 2)⁻¹| * n) * ‖iteratedFDeriv ℝ (j + 2) g x‖ := by
  let b := stdOrthonormalBasis ℝ (Space n)
  let d : Fin (Module.finrank ℝ (Space n)) → SchwartzMap (Space n) ℂ :=
    fun i ↦ ∂_{b i} (∂_{b i} g)
  have he : (⇑(schwartzLap g) : Space n → ℂ) =
      fun y ↦ (-(2 * Real.pi) ^ 2)⁻¹ • (∑ i, d i y) := by
    unfold schwartzLap
    rw [SchwartzMap.laplacian_eq_sum b]
    funext y
    simp only [smul_apply, sum_apply, d]
  have hs : ContDiff ℝ (j : ℕ) (fun y ↦ ∑ i, d i y) :=
    ContDiff.sum fun i _ ↦ (d i).smooth (j : ℕ)
  rw [he]
  change ‖iteratedFDeriv ℝ j ((-(2 * Real.pi) ^ 2)⁻¹ • (fun y ↦ ∑ i, d i y)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply hs.contDiffAt, norm_smul, Real.norm_eq_abs,
    iteratedFDeriv_fun_sum_apply (fun i _ ↦ ((d i).smooth (j : ℕ)).contDiffAt)]
  rw [mul_assoc]
  gcongr
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Space n)), ‖iteratedFDeriv ℝ (j + 2) g x‖ := by
      apply Finset.sum_le_sum
      intro i hi
      have hn : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
      unfold d
      have h := iteratedFDeriv_line_bound (∂_{b i} g) (b i) x j
      have h' := iteratedFDeriv_line_bound g (b i) x (j + 1)
      rw [hn, one_mul] at h h'
      exact h.trans h'
    _ = _ := by simp [Space, nsmul_eq_mul]

private theorem iteratedFDeriv_lap_iterate_bound (g : SchwartzMap (Space n) ℂ)
    (x : Space n) (k j : ℕ) :
    ‖iteratedFDeriv ℝ j (⇑((schwartzLap^[k]) g)) x‖ ≤
      (|( -(2 * Real.pi) ^ 2)⁻¹| * n) ^ k * ‖iteratedFDeriv ℝ (j + 2 * k) g x‖ := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    have he : j + 2 + 2 * k = j + 2 * (k + 1) := by omega
    refine (iteratedFDeriv_lap_bound _ _ _).trans ?_
    rw [← he]
    exact mul_le_mul_of_nonneg_left (ih (j + 2)) (by positivity)

private theorem bump_power_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] [FiniteDimensional ℝ E] {k : ℕ} (hk : k ≠ 0) :
    HasCompactSupport (fun x : E ↦ unitBump E x ^ k) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 2)
  intro x hx
  by_contra hn
  have hh : 2 ≤ ‖x‖ := by simpa [Metric.mem_closedBall] using le_of_lt (lt_of_not_ge
    (show ¬ ‖x‖ ≤ 2 by simpa [Metric.mem_closedBall] using hn))
  exact hx (by simp [bump_zero hh, zero_pow hk])

private theorem nat_bump_power_bound {p : ℝ} (hp : 1 < p) {k a : ℕ} (hk0 : k ≠ 0)
    (hk : (k : ℝ) / p ≤ ((k - 2 * a : ℕ) : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space n,
      |fractionalLaplacian a (fun x : Space n ↦ unitBump (Space n) x ^ k) x| ≤
        C * (unitBump (Space n) x ^ k) ^ (1 / p) := by
  let b := unitBump (Space n)
  have hf : ContDiff ℝ ∞ (fun x ↦ b x ^ k) := b.contDiff.pow k
  have hc : HasCompactSupport (fun x ↦ b x ^ k) := bump_power_compact hk0
  obtain ⟨C, hC, h⟩ := deriv_power_cutoff b.contDiff b.hasCompactSupport
    b.nonneg' (fun _ ↦ b.le_one) hp hk
  let B : ℝ := (2 * Real.pi) ^ (2 * (a : ℝ))
  let D : ℝ := (|( -(2 * Real.pi) ^ 2)⁻¹| * n) ^ a
  have hB : 0 ≤ B := by unfold B; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨B * D * C, by positivity, fun x ↦ ?_⟩
  rw [frac_nat hf hc, abs_mul, abs_of_nonneg hB]
  have he : ‖iteratedFDeriv ℝ (2 * a) (⇑(realSchwartz _ hf hc)) x‖ =
      ‖iteratedFDeriv ℝ (2 * a) (fun x ↦ b x ^ k) x‖ :=
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left hf.contDiffAt (by
      exact WithTop.coe_le_coe.mpr le_top)
  have hh := iteratedFDeriv_lap_iterate_bound (realSchwartz _ hf hc) x a 0
  rw [norm_iteratedFDeriv_zero, zero_add, he] at hh
  calc
    _ ≤ B * (D * ‖iteratedFDeriv ℝ (2 * a) (fun x ↦ b x ^ k) x‖) :=
      mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hh) hB
    _ ≤ B * (D * (C * (b x ^ k) ^ (1 / p))) := by gcongr; exact h x
    _ = _ := by ring

private theorem separable_smooth {f : ℝ → ℝ} {g : Space n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun z : Spacetime n ↦ f z.1 * g z.2) :=
  (hf.comp contDiff_fst).mul (hg.comp contDiff_snd)

private theorem separable_compact {f : ℝ → ℝ} {g : Space n → ℝ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (fun z : Spacetime n ↦ f z.1 * g z.2) := by
  apply HasCompactSupport.of_support_subset_isCompact (hf.prod hg)
  intro z hz
  have h := mul_ne_zero_iff.mp hz
  exact ⟨subset_tsupport _ h.1, subset_tsupport _ h.2⟩

private theorem separable_time {f : ℝ → ℝ} {g : Space n → ℝ}
    (hf : ContDiff ℝ ∞ f) (z : Spacetime n) :
    timeDerivative (fun w : Spacetime n ↦ f w.1 * g w.2) z = deriv f z.1 * g z.2 := by
  change deriv (fun y ↦ f y * g z.2) z.1 = deriv f z.1 * g z.2
  exact ((hf.differentiable (by simp) z.1).hasDerivAt.mul_const (g z.2)).deriv

private theorem separable_time_two {f : ℝ → ℝ} {g : Space n → ℝ}
    (hf : ContDiff ℝ ∞ f) (z : Spacetime n) :
    timeDerivative (timeDerivative (fun w : Spacetime n ↦ f w.1 * g w.2)) z =
      iteratedDeriv 2 f z.1 * g z.2 := by
  have h : timeDerivative (fun w : Spacetime n ↦ f w.1 * g w.2) =
      fun w : Spacetime n ↦ deriv f w.1 * g w.2 := funext (separable_time hf)
  have hd : ContDiff ℝ ∞ (deriv f) := ContDiff.deriv' (by simpa using hf)
  rw [h, separable_time hd, show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one]


private theorem iteratedDeriv_dilate {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) (T t : ℝ) :
    iteratedDeriv j (dilate T f) t = (T⁻¹) ^ j * iteratedDeriv j f (T⁻¹ * t) := by
  exact congrFun (iteratedDeriv_comp_const_mul (hf.of_le (by exact_mod_cast le_top)) T⁻¹) t

private structure TimeCutoff (p : ℝ) where
  eta : ℝ → ℝ
  smooth : ContDiff ℝ ∞ eta
  compact : HasCompactSupport eta
  nonneg : ∀ t, 0 ≤ eta t
  le_one : ∀ t, eta t ≤ 1
  at_zero : eta 0 = 1
  supported : ∀ j ≤ 2, ∀ t, 2 < |t| → iteratedDeriv j eta t = 0
  C : ℝ
  C_one : 1 ≤ C
  bound : ∀ j ≤ 2, ∀ t, |iteratedDeriv j eta t| ≤ C * eta t ^ (1 / p)

private theorem exists_timeCutoff {p : ℝ} (hp : 1 < p) : Nonempty (TimeCutoff p) := by
  classical
  obtain ⟨k, hk0, hk⟩ := exists_cutoff_power hp 2
  let b := unitBump ℝ
  let f : ℝ → ℝ := fun t ↦ b t ^ k
  have hs : ContDiff ℝ ∞ f := b.contDiff.pow _
  have hc : HasCompactSupport f := bump_power_compact hk0.ne'
  have hb (j : ℕ) (hj : j ≤ 2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t,
      |iteratedDeriv j f t| ≤ C * f t ^ (1 / p) := by
    obtain ⟨C, hC, h⟩ := deriv_power_cutoff b.contDiff b.hasCompactSupport b.nonneg'
      (fun _ ↦ b.le_one) hp (hk.trans (by exact_mod_cast Nat.sub_le_sub_left hj k))
    refine ⟨C, hC, fun t ↦ ?_⟩
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact h t
  obtain ⟨A, hA, HA⟩ := hb 0 (by decide)
  obtain ⟨B, hB, HB⟩ := hb 1 (by decide)
  obtain ⟨C, hC, HC⟩ := hb 2 (by decide)
  refine ⟨⟨f, hs, hc, fun t ↦ pow_nonneg (b.nonneg' t) _, fun _ ↦ pow_le_one₀ b.nonneg b.le_one,
    by simp [f, b, bump_one], ?_, 1 + A + B + C, by linarith, ?_⟩⟩
  · intro j hj t ht
    have hts : t ∉ tsupport f := by
      intro h
      have hh : tsupport f ⊆ Metric.closedBall (0 : ℝ) 2 := by
        apply closure_minimal _ Metric.isClosed_closedBall
        intro y hy
        by_contra hn
        have hn' : 2 ≤ |y| := (lt_of_not_ge (show ¬ |y| ≤ 2 by
          simpa [Metric.mem_closedBall, Real.dist_eq] using hn)).le
        exact hy (by simp [f, b, bump_zero (by rwa [Real.norm_eq_abs]), zero_pow hk0.ne'])
      exact (not_le_of_gt ht) (by simpa [Metric.mem_closedBall, Real.dist_eq] using hh h)
    apply abs_eq_zero.mp
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      image_eq_zero_of_notMem_tsupport (fun h ↦ hts (tsupport_iteratedFDeriv_subset j h)), norm_zero]
  · intro j hj t
    have hn : 0 ≤ f t ^ (1 / p) := Real.rpow_nonneg (pow_nonneg b.nonneg _) _
    interval_cases j
    · exact (HA t).trans (mul_le_mul_of_nonneg_right (by linarith) hn)
    · exact (HB t).trans (mul_le_mul_of_nonneg_right (by linarith) hn)
    · exact (HC t).trans (mul_le_mul_of_nonneg_right (by linarith) hn)

/- The spatial test estimates allow an error on the complement of an exhausting
   sequence of sets. On each bounded time interval this error tends to zero. -/

private structure SpatialTests (n : ℕ) (p : ℝ) (orders : Finset ℝ) (u : Spacetime n → ℝ) where
  f : ℕ → Space n → ℝ
  w : Space n → ℝ
  s : ℕ → Set (Space n)
  C : ℝ
  C_one : 1 ≤ C
  smooth : ∀ N, ContDiff ℝ ∞ (f N)
  compact : ∀ N, HasCompactSupport (f N)
  nonneg : ∀ N x, 0 ≤ f N x
  le_one : ∀ N x, f N x ≤ 1
  plateau : ∀ N x, ‖x‖ ≤ 1 → f N x = f N 0
  positive : ∃ c : ℝ, 0 < c ∧ ∀ N, c ≤ f N 0
  weight_integrable : Integrable w
  le_weight : ∀ N x, f N x ≤ w x
  measurable_s : ∀ N, MeasurableSet (s N)
  nested : ∀ N, s 0 ⊆ s N
  exhaust : ∀ x, ∀ᶠ N in atTop, x ∈ s N
  frac_le : ∀ a ∈ orders, ∀ N x, |fractionalLaplacian a (f N) x| ≤ C * w x
  frac_inside : ∀ a ∈ orders, ∀ N x, x ∈ s N →
    |fractionalLaplacian a (f N) x| ≤ C * (f N x ^ (1 / p) * w x ^ (1 / (p / (p - 1))))
  tail : ∀ R T : ℝ, 1 ≤ R → 0 < T →
    Integrable ({z : Spacetime n | |z.1| ≤ 2 * T ∧ R⁻¹ • z.2 ∉ s 0}.indicator
      (fun z ↦ |u z| * w (R⁻¹ • z.2))) (timeMeasure n)

private theorem young_weighted {p q u f w B : ℝ} (hpq : p.HolderConjugate q)
    (hf : 0 ≤ f) (hw : 0 ≤ w) (hB : 0 ≤ B) :
    |u| * (B * (f ^ (1 / p) * w ^ (1 / q))) - |u| ^ p * f ≤ B ^ q * w := by
  have h := Real.young_inequality_of_nonneg
    (show 0 ≤ |u| * f ^ (1 / p) by positivity)
    (show 0 ≤ B * w ^ (1 / q) by positivity) hpq
  rw [Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hf _), ← Real.rpow_mul hf,
    one_div_mul_cancel hpq.pos.ne', Real.rpow_one, Real.mul_rpow hB (Real.rpow_nonneg hw _),
    ← Real.rpow_mul hw, one_div_mul_cancel hpq.symm.pos.ne', Real.rpow_one] at h
  have h1 := div_le_self (show 0 ≤ |u| ^ p * f by positivity) hpq.lt.le
  have h2 := div_le_self (show 0 ≤ B ^ q * w by positivity) hpq.symm.lt.le
  calc
    _ = (|u| * f ^ (1 / p)) * (B * w ^ (1 / q)) - |u| ^ p * f := by ring
    _ ≤ _ := by linarith

set_option maxHeartbeats 850000 in
private theorem pointwise_test_estimate {p σ δ R : ℝ} {u : Spacetime n → ℝ}
    (hp : 1 < p) (_hδ : 0 < δ) (hσ : 2 * δ ≤ σ) (hR : 1 ≤ R)
    (S : SpatialTests n p {σ, 2 * δ, δ} u) (E : TimeCutoff p) (N : ℕ) (z : Spacetime n) :
    let T := R ^ (2 * δ)
    let e := dilate T E.eta
    let f := dilate R (S.f N)
    let ψ := fun z : Spacetime n ↦ e z.1 * f z.2
    let L := iteratedDeriv 2 e z.1 * f z.2 +
      e z.1 * fractionalLaplacian σ f z.2 +
      e z.1 * fractionalLaplacian (2 * δ) f z.2 -
      2 * (deriv e z.1 * fractionalLaplacian δ f z.2)
    let B := (5 * E.C * S.C) * R ^ (-4 * δ)
    let v := S.w (R⁻¹ • z.2)
    u z * L - |u z| ^ p * ψ z ≤
      (if |z.1| ≤ 2 * T then B ^ (p / (p - 1)) * v else 0) +
      (if |z.1| ≤ 2 * T ∧ R⁻¹ • z.2 ∉ S.s N then B * (|u z| * v) else 0) := by
  classical
  dsimp only
  let T := R ^ (2 * δ)
  let t := T⁻¹ * z.1
  let x := R⁻¹ • z.2
  let η := E.eta t
  let f := S.f N x
  let w := S.w x
  let q := p / (p - 1)
  let b := R ^ (-4 * δ)
  let B := (5 * E.C * S.C) * b
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hT : 0 < T := by unfold T; positivity
  have hη : 0 ≤ η := E.nonneg _
  have hf : 0 ≤ f := S.nonneg _ _
  have hw : 0 ≤ w := hf.trans (S.le_weight _ _)
  have heC : 0 ≤ E.C := zero_le_one.trans E.C_one
  have hsC : 0 ≤ S.C := zero_le_one.trans S.C_one
  have hb : 0 ≤ b := by unfold b; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hs₁ : ∀ t', deriv (dilate T E.eta) t' = T⁻¹ * deriv E.eta (T⁻¹ * t') := by
    intro t'
    simpa only [iteratedDeriv_one, pow_one] using iteratedDeriv_dilate E.smooth 1 T t'
  rw [iteratedDeriv_dilate E.smooth, hs₁, frac_dilate _ _ hR0, frac_dilate _ _ hR0,
    frac_dilate _ _ hR0]
  change u z *
      (T⁻¹ ^ 2 * iteratedDeriv 2 E.eta t * f +
        η * (R ^ (-2 * σ) * fractionalLaplacian σ (S.f N) x) +
        η * (R ^ (-2 * (2 * δ)) * fractionalLaplacian (2 * δ) (S.f N) x) -
        2 * (T⁻¹ * deriv E.eta t * (R ^ (-2 * δ) * fractionalLaplacian δ (S.f N) x))) -
        |u z| ^ p * (η * f) ≤
      (if |z.1| ≤ 2 * T then B ^ q * w else 0) +
        (if |z.1| ≤ 2 * T ∧ x ∉ S.s N then B * (|u z| * w) else 0)
  have htime : |t| = |z.1| / T := by
    simp [t, abs_mul, abs_of_pos (inv_pos.mpr hT), div_eq_mul_inv, mul_comm]
  by_cases ht : |z.1| ≤ 2 * T
  swap
  · have hh : 2 < |t| := by rw [htime, lt_div_iff₀ hT]; exact lt_of_not_ge ht
    have h0 : E.eta t = 0 := by simpa using E.supported 0 (by decide) t hh
    have h1 : deriv E.eta t = 0 := by simpa using E.supported 1 (by decide) t hh
    have h2 := E.supported 2 (by decide) t hh
    simp [ht, η, h0, h1, h2]
  let M := if x ∈ S.s N then f ^ (1 / p) * w ^ (1 / q) else w
  have hM : 0 ≤ M := by unfold M; split <;> positivity
  have hfM : f ≤ M := by
    unfold M
    split
    · have hsum : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
      calc
        f = f ^ (1 / p) * f ^ (1 / q) := by
          rw [← Real.rpow_add' hf (by rw [hsum]; norm_num), hsum, Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hf (S.le_weight _ _) (by
          have := hpq.symm.pos; positivity)) (Real.rpow_nonneg hf _)
    · exact S.le_weight _ _
  have hfrac (a : ℝ) (ha : a ∈ ({σ, 2 * δ, δ} : Finset ℝ)) :
      |fractionalLaplacian a (S.f N) x| ≤ S.C * M := by
    by_cases h : x ∈ S.s N
    · simpa [M, h, f, w, q] using S.frac_inside a ha N x h
    · simpa [M, h, w] using S.frac_le a ha N x
  have heta (j : ℕ) (hj : j ≤ 2) : |iteratedDeriv j E.eta t| ≤ E.C * η ^ (1 / p) :=
    E.bound j hj t
  have h0 : |η| ≤ E.C * η ^ (1 / p) := by simpa [η] using heta 0 (by decide)
  have h1 : |deriv E.eta t| ≤ E.C * η ^ (1 / p) := by simpa using heta 1 (by decide)
  have h2 := heta 2 (by decide)
  have hT1 : T⁻¹ = R ^ (-2 * δ) := by simp [T, Real.rpow_neg hR0.le, neg_mul]
  have hT2 : T⁻¹ ^ 2 = b := by
    rw [hT1, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
    congr 1
    push_cast
    ring
  have hTS : T⁻¹ * R ^ (-2 * δ) = b := by
    rw [hT1, ← Real.rpow_add hR0]
    congr 1
    ring
  have hS : R ^ (-2 * σ) ≤ b := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hD : R ^ (-2 * (2 * δ)) = b := by congr 1; ring
  let L := T⁻¹ ^ 2 * iteratedDeriv 2 E.eta t * f +
      η * (R ^ (-2 * σ) * fractionalLaplacian σ (S.f N) x) +
      η * (R ^ (-2 * (2 * δ)) * fractionalLaplacian (2 * δ) (S.f N) x) -
      2 * (T⁻¹ * deriv E.eta t * (R ^ (-2 * δ) * fractionalLaplacian δ (S.f N) x))
  change u z * L - |u z| ^ p * (η * f) ≤ _
  have hCe : 0 ≤ E.C * η ^ (1 / p) := by positivity
  have hL : |L| ≤ B * (η ^ (1 / p) * M) := by
    have hA : |T⁻¹ ^ 2 * iteratedDeriv 2 E.eta t * f| ≤ b * (E.C * η ^ (1 / p)) * (S.C * M) := by
      have hh : f ≤ S.C * M := hfM.trans (le_mul_of_one_le_left hM S.C_one)
      rw [abs_mul, abs_mul, hT2, abs_of_nonneg hb, abs_of_nonneg hf]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h2 hb) hh hf (by positivity)
    have hX (a : ℝ) (ha : a ∈ ({σ, 2 * δ, δ} : Finset ℝ)) (hs : R ^ (-2 * a) ≤ b) :
        |η * (R ^ (-2 * a) * fractionalLaplacian a (S.f N) x)| ≤
          b * (E.C * η ^ (1 / p)) * (S.C * M) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ R ^ (-2 * a))]
      have H := mul_le_mul h0 (mul_le_mul hs (hfrac a ha) (abs_nonneg _) hb)
        (by positivity) hCe
      exact H.trans_eq (by ring)
    have hY : |2 * (T⁻¹ * deriv E.eta t *
        (R ^ (-2 * δ) * fractionalLaplacian δ (S.f N) x))| ≤
        2 * (b * (E.C * η ^ (1 / p)) * (S.C * M)) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hT), abs_of_nonneg (by positivity : 0 ≤ R ^ (-2 * δ))]
      have h := mul_le_mul h1 (hfrac δ (by simp)) (abs_nonneg _) hCe
      calc
        _ = 2 * ((T⁻¹ * R ^ (-2 * δ)) *
          (|deriv E.eta t| * |fractionalLaplacian δ (S.f N) x|)) := by ring
        _ ≤ _ := by rw [hTS]; nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * b by positivity)]
    have htri (a b c d : ℝ) : |a + b + c - d| ≤ |a| + |b| + |c| + |d| :=
      (abs_sub _ _).trans (add_le_add
        ((abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)) le_rfl)
    unfold L
    exact (htri _ _ _ _).trans ((add_le_add (add_le_add (add_le_add hA (hX σ (by simp) hS))
        (hX (2 * δ) (by simp) hD.le)) hY).trans_eq (by unfold B; ring))
  have hu : u z * L ≤ |u z| * (B * (η ^ (1 / p) * M)) := by
    calc
      _ ≤ |u z * L| := le_abs_self _
      _ = |u z| * |L| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (abs_nonneg _)
  by_cases hx : x ∈ S.s N
  · simp only [ht, hx, not_true_eq_false, and_false, if_true, if_false, add_zero]
    have hy := young_weighted (u := u z) hpq (mul_nonneg hη hf) hw hB
    rw [Real.mul_rpow hη hf] at hy
    refine (sub_le_sub_right hu _).trans ?_
    simpa only [M, hx, if_true, mul_assoc] using hy
  · simp only [ht, hx, not_false_eq_true, and_true, if_true]
    have hη1 := Real.rpow_le_one hη (E.le_one _) (by have := hpq.pos; positivity : 0 ≤ 1 / p)
    have hh : B * (η ^ (1 / p) * M) ≤ B * w := by
      simp only [M, hx, if_false]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hw hη1) hB
    have ha := hu.trans (mul_le_mul_of_nonneg_left hh (abs_nonneg _))
    nlinarith only [ha, (show 0 ≤ |u z| ^ p * (η * f) by positivity),
      (show 0 ≤ B ^ q * w by positivity)]


private theorem indicator_tails_tendsto {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} [l.IsCountablyGenerated] {F : α → ℝ} (hF : Integrable F μ) (s : ι → Set α)
    (hs : ∀ i, MeasurableSet (s i)) (he : ∀ x, ∀ᶠ i in l, x ∉ s i) :
    Tendsto (fun i ↦ ∫ x, (s i).indicator F x ∂μ) l (𝓝 0) := by
  rw [← integral_zero α ℝ (μ := μ)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖F x‖)
    (Eventually.of_forall fun i ↦ (hF.indicator (hs i)).1) ?_ hF.norm ?_
  · exact Eventually.of_forall fun i ↦ Eventually.of_forall fun x ↦ by
      by_cases h : x ∈ s i <;> simp [h]
  · exact Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <|
      (he x).mono fun _ h ↦ (indicator_of_notMem h _).symm

private def timeBox {n : ℕ} (T : ℝ) (w : Space n → ℝ) (R : ℝ) (z : Spacetime n) : ℝ :=
  if |z.1| ≤ 2 * T then w (R⁻¹ • z.2) else 0

private theorem timeBox_integral {w : Space n → ℝ} (hw : Integrable w) (hw0 : ∀ x, 0 ≤ w x)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    Integrable (timeBox T w R) (timeMeasure n) ∧
      (∫ z, timeBox T w R z ∂timeMeasure n) ≤ 4 * T * R ^ n * ∫ x, w x := by
  let b : ℝ → ℝ := (Metric.closedBall (0 : ℝ) (2 * T)).indicator (fun _ ↦ 1)
  have he : timeBox T w R = fun z ↦ b z.1 * w (R⁻¹ • z.2) := by
    funext z
    by_cases hz : |z.1| ≤ 2 * T <;> simp [timeBox, b, Metric.mem_closedBall, hz]
  have hb : Integrable b := integrable_indicator_iff Metric.isClosed_closedBall.measurableSet |>.2
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hs : Integrable (fun x ↦ w (R⁻¹ • x)) :=
    (integrable_comp_smul_iff volume w (inv_ne_zero hR.ne')).2 hw
  have hi : Integrable (timeBox T w R) (volume : Measure (Spacetime n)) := by
    rw [he, Measure.volume_eq_prod]
    exact hb.mul_prod hs
  refine ⟨hi.mono_measure Measure.restrict_le_self, ?_⟩
  have H := integral_mono_measure (μ := timeMeasure n) Measure.restrict_le_self
    (Eventually.of_forall fun z ↦ by by_cases hz : |z.1| ≤ 2 * T <;> simp [timeBox, hz, hw0]) hi
  refine H.trans_eq ?_
  rw [he, Measure.volume_eq_prod]
  rw [integral_prod_mul b (fun x ↦ w (R⁻¹ • x)),
    Measure.integral_comp_inv_smul_of_nonneg _ _ hR.le]
  have hbi : ∫ t, b t = 4 * T := by
    dsimp only [b]
    rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
      Real.volume_real_closedBall (by positivity), smul_eq_mul, mul_one]
    ring
  rw [hbi]
  simp [Space, smul_eq_mul, mul_assoc]

set_option maxHeartbeats 1300000 in
private theorem integrate_test {p σ δ R : ℝ} {u : Spacetime n → ℝ} {u₁ : Space n → ℝ}
    (hp : 1 < p) (hδ : 0 < δ) (hσ : 2 * δ ≤ σ) (hR : 1 ≤ R)
    (hu : GlobalWeakSolution σ δ p u₁ u)
    (S : SpatialTests n p {σ, 2 * δ, δ} u) (E : TimeCutoff p) (N : ℕ) :
    let T := R ^ (2 * δ)
    let B := (5 * E.C * S.C) * R ^ (-4 * δ)
    let B₀ := (5 * E.C * S.C) ^ (p / (p - 1)) * 4 * (∫ x, S.w x)
    (∫ x, u₁ x * dilate R (S.f N) x) ≤
      B₀ * R ^ (-4 * δ * (p / (p - 1)) + (n : ℝ) + 2 * δ) +
        ∫ z, (if |z.1| ≤ 2 * T ∧ R⁻¹ • z.2 ∉ S.s N then B * (|u z| * S.w (R⁻¹ • z.2)) else 0)
          ∂timeMeasure n := by
  classical
  dsimp only
  let T := R ^ (2 * δ)
  let e := dilate T E.eta
  let f := dilate R (S.f N)
  let ψ := fun z : Spacetime n ↦ e z.1 * f z.2
  let B := (5 * E.C * S.C) * R ^ (-4 * δ)
  let q := p / (p - 1)
  let W := timeBox T S.w R
  let tail : Set (Spacetime n) := {z | |z.1| ≤ 2 * T ∧ R⁻¹ • z.2 ∉ S.s 0}
  let far (j : ℕ) : Set (Spacetime n) := {z | R⁻¹ • z.2 ∉ S.s j}
  let Err := fun z : Spacetime n ↦
    if |z.1| ≤ 2 * T ∧ R⁻¹ • z.2 ∉ S.s N then B * (|u z| * S.w (R⁻¹ • z.2)) else 0
  have hFar (j : ℕ) : MeasurableSet (far j) := by
    exact (S.measurable_s j).compl.preimage (by fun_prop)
  have hErr : Err = (far N).indicator (fun z ↦ B * tail.indicator
      (fun z ↦ |u z| * S.w (R⁻¹ • z.2)) z) := by
    funext z
    have H := S.nested N
    unfold Err far tail
    by_cases h : R⁻¹ • z.2 ∈ S.s N
    · simp [h]
    · have h0 : R⁻¹ • z.2 ∉ S.s 0 := fun h0 ↦ h (H h0)
      by_cases ht : |z.1| ≤ 2 * T <;> simp [h, h0, ht]
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hT : 0 < T := by unfold T; positivity
  have hw0 (x : Space n) := (S.nonneg 0 x).trans (S.le_weight 0 x)
  obtain ⟨hW, hWi⟩ := timeBox_integral S.weight_integrable hw0 hR0 hT
  have hEi : Integrable Err (timeMeasure n) := by
    rw [hErr]
    exact ((S.tail R T hR hT).const_mul B).indicator (hFar N)
  have he := dilate_smooth E.smooth T
  have hfs := dilate_smooth (S.smooth N) R
  obtain ⟨hU, ha, hb, hc, hd, hweak⟩ := hu.2 ψ (separable_smooth he hfs)
    (separable_compact (dilate_compact E.compact hT.ne') (dilate_compact (S.compact N) hR0.ne'))
  have hRewrite (z : Spacetime n) :
      u z * (iteratedDeriv 2 e z.1 * f z.2 +
        e z.1 * fractionalLaplacian σ f z.2 +
        e z.1 * fractionalLaplacian (2 * δ) f z.2 -
        2 * (deriv e z.1 * fractionalLaplacian δ f z.2)) =
      (u z * timeDerivative (timeDerivative ψ) z +
        u z * fractionalLaplacian σ (fun x ↦ ψ (z.1, x)) z.2 +
        u z * fractionalLaplacian (2 * δ) (fun x ↦ ψ (z.1, x)) z.2) -
        2 * (u z * fractionalLaplacian δ (fun x ↦ timeDerivative ψ (z.1, x)) z.2) := by
    have ht (w : Spacetime n) : timeDerivative ψ w = deriv e w.1 * f w.2 := separable_time he w
    have htt := separable_time_two (g := f) he z
    change timeDerivative (timeDerivative ψ) z = _ at htt
    rw [htt]
    simp only [ht, ψ, frac_const]
    ring
  let K := fun z : Spacetime n ↦
    (u z * timeDerivative (timeDerivative ψ) z +
      u z * fractionalLaplacian σ (fun x ↦ ψ (z.1, x)) z.2 +
      u z * fractionalLaplacian (2 * δ) (fun x ↦ ψ (z.1, x)) z.2) -
      2 * (u z * fractionalLaplacian δ (fun x ↦ timeDerivative ψ (z.1, x)) z.2)
  have hK : Integrable K (timeMeasure n) := ((ha.add hb).add hc).sub (hd.const_mul 2)
  have hpw (z : Spacetime n) : K z - |u z| ^ p * ψ z ≤ B ^ q * W z + Err z := by
    unfold K
    rw [← hRewrite]
    have h := pointwise_test_estimate hp hδ hσ hR S E N z
    simpa [T, e, f, ψ, B, q, W, Err, timeBox, apply_ite (B ^ q * ·)] using h
  have hI := integral_mono (hK.sub hU) ((hW.const_mul (B ^ q)).add hEi) hpw
  change (∫ z, K z - |u z| ^ p * ψ z ∂timeMeasure n) ≤
    ∫ z, B ^ q * W z + Err z ∂timeMeasure n at hI
  rw [integral_sub hK hU, integral_add (hW.const_mul (B ^ q)) hEi, integral_const_mul] at hI
  have hK' : ∫ z, K z ∂timeMeasure n =
      (∫ z, u z * timeDerivative (timeDerivative ψ) z ∂timeMeasure n) +
      (∫ z, u z * fractionalLaplacian σ (fun x ↦ ψ (z.1, x)) z.2 ∂timeMeasure n) +
      (∫ z, u z * fractionalLaplacian (2 * δ) (fun x ↦ ψ (z.1, x)) z.2 ∂timeMeasure n) -
      2 * (∫ z, u z * fractionalLaplacian δ
        (fun x ↦ timeDerivative ψ (z.1, x)) z.2 ∂timeMeasure n) := by
    unfold K
    have hsub := integral_sub ((ha.add hb).add hc) (hd.const_mul 2)
    have hadd := integral_add (ha.add hb) hc
    simp only [Pi.add_apply] at hsub hadd
    rw [hsub, hadd, integral_add ha hb, integral_const_mul]
  have h0 : ∀ x, ψ (0, x) = f x := by intro x; simp [ψ, e, dilate, E.at_zero]
  dsimp only at hweak
  simp_rw [h0] at hweak
  rw [hK'] at hI
  have hBound : B ^ q * (∫ z, W z ∂timeMeasure n) ≤
      (5 * E.C * S.C) ^ q * 4 * (∫ x, S.w x) *
        R ^ (-4 * δ * q + (n : ℝ) + 2 * δ) := by
    refine (mul_le_mul_of_nonneg_left hWi (Real.rpow_nonneg (by
      have := E.C_one
      have := S.C_one
      unfold B
      positivity) _)).trans_eq ?_
    have hX : 0 ≤ 5 * E.C * S.C := by
      have := E.C_one
      have := S.C_one
      positivity
    unfold B T
    rw [Real.mul_rpow hX (by positivity), ← Real.rpow_mul hR0.le, ← Real.rpow_natCast,
      Real.rpow_add hR0, Real.rpow_add hR0]
    ring
  change (∫ x, u₁ x * f x) ≤ _ + ∫ z, Err z ∂timeMeasure n
  linarith only [hweak, hI, hBound]

/- Young's inequality bounds the initial pairing by a multiple of
   R^(n + 2δ - 4δ p/(p-1)) and a term tending to zero as the spatial sets exhaust. -/

private theorem subcritical_test {p σ δ : ℝ} {u : Spacetime n → ℝ} {u₁ : Space n → ℝ}
    (hδ : 0 < δ) (hσ : 2 * δ ≤ σ) (hn : 2 * δ < n) (hp : 1 < p)
    (hpp : p < 1 + 4 * δ / ((n : ℝ) - 2 * δ))
    (h₁ : Integrable u₁) (hpos : 0 < ∫ x, u₁ x) (hu : GlobalWeakSolution σ δ p u₁ u)
    (S : SpatialTests n p {σ, 2 * δ, δ} u) : False := by
  classical
  let E := Classical.choice (exists_timeCutoff hp)
  let q := p / (p - 1)
  let e := -4 * δ * q + (n : ℝ) + 2 * δ
  let C := (5 * E.C * S.C) ^ q * 4 * (∫ x, S.w x)
  let I := ∫ x, u₁ x
  obtain ⟨c, hc, hc0⟩ := S.positive
  have hci : 0 < c * I := mul_pos hc hpos
  have hqp : (p - 1) * ((n : ℝ) - 2 * δ) < 4 * δ :=
    (lt_div_iff₀ (sub_pos.mpr hn)).mp (by linarith)
  have he : e < 0 := by
    have hpa : 0 < p - 1 := by linarith
    unfold e q
    rw [← mul_lt_mul_iff_right₀ hpa]
    field_simp
    nlinarith
  have htend : Tendsto (fun R : ℝ ↦ C * R ^ e) atTop (𝓝 0) := by
    simpa only [neg_neg, mul_zero] using (tendsto_rpow_neg_atTop (neg_pos.mpr he)).const_mul C
  have ht₁ := indicator_tails_tendsto (l := (atTop : Filter ℝ)) h₁.abs
    (fun R ↦ {x : Space n | R < ‖x‖}) (fun R ↦ measurableSet_lt measurable_const (by fun_prop))
    (fun x ↦ eventually_ge_atTop ‖x‖ |>.mono fun R h ↦ not_lt_of_ge h)
  obtain ⟨R, hR, hsmall, htR⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((htend.eventually (gt_mem_nhds (show (0 : ℝ) < c * I / 4 by positivity))).and
      (ht₁.eventually (gt_mem_nhds (show (0 : ℝ) < c * I / 4 by positivity))))).exists
  have hR0 := zero_lt_one.trans_le hR
  let T := R ^ (2 * δ)
  let B := (5 * E.C * S.C) * R ^ (-4 * δ)
  let tail : Set (Spacetime n) := {z | |z.1| ≤ 2 * T ∧ R⁻¹ • z.2 ∉ S.s 0}
  let g := fun z : Spacetime n ↦ B * tail.indicator (fun z ↦ |u z| * S.w (R⁻¹ • z.2)) z
  let far (j : ℕ) : Set (Spacetime n) := {z | R⁻¹ • z.2 ∉ S.s j}
  have hfin := indicator_tails_tendsto (l := (atTop : Filter ℕ)) ((S.tail R T hR (by unfold T; positivity)).const_mul B)
    far (fun j ↦ (S.measurable_s j).compl.preimage (by fun_prop))
    (fun z ↦ by simpa [far] using S.exhaust (R⁻¹ • z.2))
  obtain ⟨N, hN⟩ := (hfin.eventually
    (gt_mem_nhds (show (0 : ℝ) < c * I / 4 by positivity))).exists
  have hErr (z : Spacetime n) : (far N).indicator g z =
      if |z.1| ≤ 2 * T ∧ R⁻¹ • z.2 ∉ S.s N then B * (|u z| * S.w (R⁻¹ • z.2)) else 0 := by
    have H := S.nested N
    unfold g far tail
    by_cases h : R⁻¹ • z.2 ∈ S.s N
    · simp [h]
    · have h0 : R⁻¹ • z.2 ∉ S.s 0 := fun h0 ↦ h (H h0)
      by_cases ht : |z.1| ≤ 2 * T <;> simp [h, h0, ht]
  change (∫ z, (far N).indicator g z ∂timeMeasure n) < c * I / 4 at hN
  simp_rw [hErr] at hN
  have hupper := integrate_test hp hδ hσ hR hu S E N
  dsimp only at hupper
  change (∫ x, u₁ x * dilate R (S.f N) x) ≤ C * R ^ e + _ at hupper
  have hi : Integrable (fun x ↦ u₁ x * dilate R (S.f N) x) := by
    refine h₁.mul_bdd (dilate_smooth (S.smooth N) R).continuous.aestronglyMeasurable (c := 1) ?_
    exact Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, dilate, abs_of_nonneg (S.nonneg _ _)]
      exact S.le_one _ _
  have hlo : S.f N 0 * I - (∫ x, u₁ x * dilate R (S.f N) x) ≤
      ∫ x, ({x : Space n | R < ‖x‖}).indicator (fun x ↦ |u₁ x|) x := by
    rw [← integral_const_mul, ← integral_sub (h₁.const_mul _) hi]
    apply integral_mono ((h₁.const_mul _).sub hi)
      (h₁.abs.indicator (measurableSet_lt measurable_const (by fun_prop)))
    intro x
    by_cases hx : R < ‖x‖
    · rw [indicator_of_mem (show x ∈ {y : Space n | R < ‖y‖} from hx)]
      have hF0 := S.nonneg N (R⁻¹ • x)
      have hF1 := S.le_one N (R⁻¹ • x)
      have h0 := S.nonneg N 0
      have h1 := S.le_one N 0
      have hb : |S.f N 0 - dilate R (S.f N) x| ≤ 1 := by
        rw [abs_le]
        unfold dilate
        exact ⟨by linarith, by linarith⟩
      calc
        _ = u₁ x * (S.f N 0 - dilate R (S.f N) x) := by simp only [Pi.sub_apply]; ring
        _ ≤ _ := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hb)
    · rw [indicator_of_notMem (show x ∉ {y : Space n | R < ‖y‖} from hx)]
      have hh : ‖R⁻¹ • x‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR0), inv_mul_le_iff₀ hR0]
        simpa using not_lt.mp hx
      simp [dilate, S.plateau N _ hh, mul_comm]
  have hciN := mul_le_mul_of_nonneg_right (hc0 N) hpos.le
  change (∫ x, ({x : Space n | R < ‖x‖}).indicator (fun x ↦ |u₁ x|) x) < c * I / 4 at htR
  change C * R ^ e < c * I / 4 at hsmall
  linarith only [hsmall, htR, hN, hupper, hlo, hciN, hci]


private theorem finite_uniform_bound {α : Type*} (A : Finset α) (P : α → ℝ → Prop)
    (h : ∀ a ∈ A, ∃ c : ℝ, P a c)
    (hm : ∀ a c d, c ≤ d → P a c → P a d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a ∈ A, P a C := by
  induction A using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨C, hC, HC⟩ := ih (fun b hb ↦ h b (Finset.mem_insert_of_mem hb))
    obtain ⟨c, hc⟩ := h a (Finset.mem_insert_self _ _)
    refine ⟨max C c, hC.trans (le_max_left _ _), ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hm _ _ _ (le_max_right _ _) hc
    · exact hm _ _ _ (le_max_left _ _) (HC _ hb)

private theorem integer_spatial {p σ δ : ℝ} {u : Spacetime n → ℝ} (hp : 1 < p)
    (hσ : 2 * δ ≤ σ) (hδ : 0 < δ)
    (hi : ∀ a ∈ ({σ, 2 * δ, δ} : Finset ℝ), ∃ k : ℕ, a = k) :
    Nonempty (SpatialTests n p {σ, 2 * δ, δ} u) := by
  obtain ⟨j, hj⟩ := exists_nat_ge (2 * σ)
  obtain ⟨k, hk0, hk⟩ := exists_cutoff_power hp j
  let b := unitBump (Space n)
  let f : Space n → ℝ := fun x ↦ b x ^ k
  let w : Space n → ℝ := (Metric.closedBall 0 2).indicator (fun _ ↦ 1)
  have f0 (x : Space n) : 0 ≤ f x := pow_nonneg b.nonneg _
  have f1 (x : Space n) : f x ≤ 1 := pow_le_one₀ b.nonneg b.le_one
  have hw (x : Space n) : f x ≤ w x := by
    by_cases h : x ∈ Metric.closedBall (0 : Space n) 2
    · simpa [w, h] using f1 x
    · have h' : 2 ≤ ‖x‖ := (lt_of_not_ge (by simpa [Metric.mem_closedBall] using h)).le
      simp [f, b, bump_zero h', zero_pow hk0.ne', w, h]
  have hwI : Integrable w := (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hb (a : ℝ) (ha : a ∈ ({σ, 2 * δ, δ} : Finset ℝ)) :
      ∃ C : ℝ, ∀ x, |fractionalLaplacian a f x| ≤ C * f x ^ (1 / p) := by
    have leσ : a ≤ σ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> linarith
    obtain ⟨A, rfl⟩ := hi a ha
    have hAj : 2 * A ≤ j := by exact_mod_cast (show 2 * (A : ℝ) ≤ j by linarith)
    obtain ⟨C, _, hC⟩ := nat_bump_power_bound (n := n) hp hk0.ne'
      (hk.trans (by exact_mod_cast Nat.sub_le_sub_left hAj k))
    exact ⟨C, hC⟩
  obtain ⟨C, hC, hc⟩ := finite_uniform_bound _ (fun a c ↦ ∀ x,
    |fractionalLaplacian a f x| ≤ c * f x ^ (1 / p)) hb
    (fun _ _ _ h hu x ↦ (hu x).trans (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (f0 x) _)))
  refine ⟨{
    f := fun _ ↦ f
    w := w
    s := fun _ ↦ univ
    C := C
    C_one := hC
    smooth := fun _ ↦ b.contDiff.pow _
    compact := fun _ ↦ bump_power_compact hk0.ne'
    nonneg := fun _ ↦ f0
    le_one := fun _ ↦ f1
    plateau := fun _ x hx ↦ by simp [f, b, bump_one hx, bump_one (by simp : ‖(0 : Space n)‖ ≤ 1)]
    positive := ⟨1, zero_lt_one, fun _ ↦ by simp [f, b, bump_one (by simp : ‖(0 : Space n)‖ ≤ 1)]⟩
    weight_integrable := hwI
    le_weight := fun _ ↦ hw
    measurable_s := fun _ ↦ MeasurableSet.univ
    nested := fun _ ↦ Subset.rfl
    exhaust := fun _ ↦ Eventually.of_forall (fun _ ↦ mem_univ _)
    frac_le := ?_
    frac_inside := ?_
    tail := by intro R T _ _; simp
  }⟩
  · intro a ha _ x
    apply (hc a ha x).trans
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
    by_cases h : x ∈ Metric.closedBall (0 : Space n) 2
    · simpa [w, h] using Real.rpow_le_one (f0 x) (f1 x) (by positivity : 0 ≤ 1 / p)
    · have h' : 2 ≤ ‖x‖ := (lt_of_not_ge (by simpa [Metric.mem_closedBall] using h)).le
      simp [f, b, bump_zero h', zero_pow hk0.ne', w, h, Real.zero_rpow (show p⁻¹ ≠ 0 by positivity)]
  · intro a ha _ x _
    by_cases h : x ∈ Metric.closedBall (0 : Space n) 2
    · simpa [w, h] using hc a ha x
    · have h' : 2 ≤ ‖x‖ := (lt_of_not_ge (by simpa [Metric.mem_closedBall] using h)).le
      simpa [f, b, bump_zero h', zero_pow hk0.ne', w, h, Real.zero_rpow (show p⁻¹ ≠ 0 by positivity)]
        using hc a ha x

private theorem weight_scale {m R : ℝ} (hm : 0 ≤ m) (hR : 1 ≤ R) (x : Space n) :
    weight m (R⁻¹ • x) ≤ R ^ m * weight m x := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  unfold weight
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR0)]
  have he : R ^ m * (1 + ‖x‖) ^ (-m) = (R⁻¹ * (1 + ‖x‖)) ^ (-m) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hR0.le,
      ← Real.rpow_neg hR0.le, neg_neg]
  rw [he]
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr hm)
  rw [mul_add, mul_one]
  exact add_le_add ((inv_le_one₀ hR0).mpr hR) le_rfl

private def spread (r : ℝ) : ℕ → Space n → ℝ
  | 0 => fun x ↦ (1 - r) * unitBump (Space n) x
  | N + 1 => fun x ↦ (1 - r) * unitBump (Space n) x + r * dilate 2 (spread r N) x

private theorem spread_smooth (r : ℝ) (N : ℕ) : ContDiff ℝ ∞ (spread r N : Space n → ℝ) := by
  induction N with
  | zero => exact contDiff_const.mul (unitBump (Space n)).contDiff
  | succ N ih =>
    exact (contDiff_const.mul (unitBump (Space n)).contDiff).add
      (contDiff_const.mul (dilate_smooth ih 2))

private theorem spread_compact (r : ℝ) (N : ℕ) : HasCompactSupport (spread r N : Space n → ℝ) := by
  induction N with
  | zero => exact (unitBump (Space n)).hasCompactSupport.mul_left
  | succ N ih =>
    exact (unitBump (Space n)).hasCompactSupport.mul_left.add
      ((dilate_compact ih (by norm_num : (2 : ℝ) ≠ 0)).mul_left)

private theorem spread_range {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (N : ℕ) (x : Space n) :
    0 ≤ spread r N x ∧ spread r N x ≤ 1 := by
  induction N generalizing x with
  | zero =>
    exact ⟨mul_nonneg (sub_nonneg.mpr hr1) (unitBump (Space n)).nonneg,
      (mul_le_of_le_one_right (sub_nonneg.mpr hr1) (unitBump (Space n)).le_one).trans (by linarith)⟩
  | succ N ih =>
    have H := ih ((2 : ℝ)⁻¹ • x)
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hr1) (unitBump (Space n)).nonneg)
      (mul_nonneg hr H.1), ?_⟩
    calc
      _ ≤ (1 - r) + r := add_le_add
        (mul_le_of_le_one_right (sub_nonneg.mpr hr1) (unitBump (Space n)).le_one)
        (mul_le_of_le_one_right hr H.2)
      _ = _ := by ring

private theorem spread_plateau (r : ℝ) (N : ℕ) (x : Space n) (hx : ‖x‖ ≤ 1) :
    spread r N x = spread r N (0 : Space n) := by
  have h0 := bump_one (by simp : ‖(0 : Space n)‖ ≤ 1)
  induction N generalizing x with
  | zero => simp [spread, bump_one hx, h0]
  | succ N ih =>
    have hh : ‖(2 : ℝ)⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul]
      norm_num
      linarith
    simp [spread, dilate, bump_one hx, h0, ih _ hh]

private theorem spread_weight_upper {m : ℝ} (hm : 0 < m) (N : ℕ) (x : Space n) :
    spread (2 ^ (-m)) N x ≤ 3 ^ m * weight m x := by
  let r : ℝ := 2 ^ (-m)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hm)
  have hs (x : Space n) : r * weight m ((2 : ℝ)⁻¹ • x) ≤ weight m x := by
    have H := weight_scale hm.le (by norm_num : (1 : ℝ) ≤ 2) x
    refine (mul_le_mul_of_nonneg_left H hr.le).trans_eq ?_
    dsimp only [r]
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel,
      Real.rpow_zero, one_mul]
  have hnear (x : Space n) (hx : ‖x‖ ≤ 2) : 1 ≤ 3 ^ m * weight m x := by
    have he : (3 : ℝ) ^ (-m) ≤ weight m x := by
      unfold weight
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hm.le)
    refine (show (3 : ℝ) ^ m * 3 ^ (-m) ≤ 3 ^ m * weight m x from
      mul_le_mul_of_nonneg_left he (by positivity)).trans_eq' ?_
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), add_neg_cancel, Real.rpow_zero]
  change spread r N x ≤ _
  induction N generalizing x with
  | zero =>
    by_cases hx : ‖x‖ ≤ 2
    · exact (spread_range hr.le hr1.le 0 x).2.trans (hnear _ hx)
    · simp [spread, bump_zero (le_of_not_ge hx)]
      exact mul_nonneg (by positivity) (weight_pos m x).le
  | succ N ih =>
    by_cases hx : ‖x‖ ≤ 2
    · exact (spread_range hr.le hr1.le _ x).2.trans (hnear _ hx)
    · simp only [spread, bump_zero (le_of_not_ge hx), mul_zero, zero_add, dilate]
      calc
        _ ≤ r * (3 ^ m * weight m ((2 : ℝ)⁻¹ • x)) := mul_le_mul_of_nonneg_left (ih _) hr.le
        _ = 3 ^ m * (r * weight m ((2 : ℝ)⁻¹ • x)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hs x) (by positivity)

private theorem spread_dyadic_lower {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    {k N : ℕ} (hkN : k ≤ N) (x : Space n) (hx : ‖x‖ ≤ (2 : ℝ) ^ k) :
    (1 - r) * r ^ k ≤ spread r N x := by
  induction k generalizing N x with
  | zero =>
    have h := bump_one (by simpa using hx)
    cases N with
    | zero => simp [spread, h]
    | succ N => simpa [spread, h] using
        (le_add_of_nonneg_right (show 0 ≤ r * dilate 2 (spread r N) x from
          mul_nonneg hr (spread_range hr hr1 _ _).1) : 1-r ≤ _)
  | succ k ih =>
    cases N with
    | zero => omega
    | succ N =>
      have hh : ‖(2 : ℝ)⁻¹ • x‖ ≤ (2 : ℝ) ^ k := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)]
        rw [pow_succ] at hx
        linarith
      have h := mul_le_mul_of_nonneg_left (ih (N := N) (by omega) _ hh) hr
      have h₀ : 0 ≤ (1 - r) * unitBump (Space n) x :=
        mul_nonneg (sub_nonneg.mpr hr1) (unitBump (Space n)).nonneg
      unfold spread dilate
      rw [pow_succ']
      linarith only [h, h₀]

private theorem dyadic_exhaust (x : Space n) : ∀ᶠ N : ℕ in atTop, ‖x‖ ≤ (2 : ℝ) ^ N :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually (eventually_ge_atTop ‖x‖)

private theorem spread_weight_lower {m : ℝ} (hm : 0 < m) (N : ℕ) (x : Space n)
    (hx : ‖x‖ ≤ (2 : ℝ) ^ N) :
    ((1 - 2 ^ (-m)) * 2 ^ (-m)) * weight m x ≤ spread (2 ^ (-m)) N x := by
  let r : ℝ := 2 ^ (-m)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hm)
  have he : ∃ k : ℕ, ‖x‖ ≤ (2 : ℝ) ^ k := (dyadic_exhaust x).exists
  let k := Nat.find he
  have hkn : k ≤ N := Nat.find_min' he hx
  have hk : ‖x‖ ≤ (2 : ℝ) ^ k := Nat.find_spec he
  have hw : (2 : ℝ) ^ k ≤ 2 * (1 + ‖x‖) := by
    cases hk0 : k with
    | zero => simp; linarith [norm_nonneg x]
    | succ j =>
      have hj : ¬ ‖x‖ ≤ (2 : ℝ) ^ j := Nat.find_min he (show j < k by omega)
      rw [pow_succ']
      linarith [lt_of_not_ge hj, norm_nonneg x]
  have H := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (2 : ℝ) ^ k) hw (neg_nonpos.mpr hm.le)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)] at H
  have hEq : ((2 : ℝ) ^ k) ^ (-m) = r ^ k := by
    dsimp only [r]
    conv_lhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [hEq] at H
  calc
    _ = (1 - r) * (r * weight m x) := by ring
    _ ≤ (1 - r) * r ^ k := mul_le_mul_of_nonneg_left H (sub_nonneg.mpr hr1.le)
    _ ≤ _ := spread_dyadic_lower hr.le hr1.le hkn x hk

private theorem spread_frac_bound {m a : ℝ} (hm : 0 < m) (ha : 0 < a) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x : Space n, |fractionalLaplacian a (unitBump (Space n)) x| ≤ C * weight m x) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (N : ℕ) (x : Space n),
      |fractionalLaplacian a (spread (2 ^ (-m)) N) x| ≤ D * weight m x := by
  let r : ℝ := 2 ^ (-m)
  let s : ℝ := 2 ^ (-2 * a)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hm)
  have hs : 0 < s := by unfold s; positivity
  have hs1 : s < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let D := ((1 - r) * C) / (1 - s)
  have hD : 0 ≤ D := div_nonneg (mul_nonneg (sub_nonneg.mpr hr1.le) hC) (sub_pos.mpr hs1).le
  have hEq : (1 - r) * C + s * D = D := by
    have H : D * (1 - s) = (1 - r) * C := div_mul_cancel₀ _ (sub_pos.mpr hs1).ne'
    linarith
  refine ⟨D, hD, ?_⟩
  intro N x
  change |fractionalLaplacian a (spread r N) x| ≤ _
  induction N generalizing x with
  | zero =>
    rw [spread, frac_const, abs_mul, abs_of_nonneg (sub_nonneg.mpr hr1.le)]
    have hh := mul_le_mul_of_nonneg_left (h x) (sub_nonneg.mpr hr1.le)
    nlinarith only [hh, congrArg (· * weight m x) hEq,
      (show 0 ≤ s * D * weight m x from mul_nonneg (mul_nonneg hs.le hD) (weight_pos m x).le)]
  | succ N ih =>
    rw [spread, frac_add (contDiff_const.mul (unitBump (Space n)).contDiff)
      (unitBump (Space n)).hasCompactSupport.mul_left
      (contDiff_const.mul (dilate_smooth (spread_smooth r N) 2))
      ((dilate_compact (spread_compact r N) (by norm_num : (2 : ℝ) ≠ 0)).mul_left)
      ha.le]
    simp only [frac_const, frac_dilate _ _ (by norm_num : (0 : ℝ) < 2)]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hr1.le), abs_mul, abs_of_pos hr, abs_mul,
      abs_of_pos hs]
    have hscale := weight_scale hm.le (by norm_num : (1 : ℝ) ≤ 2) x
    have hW : r * weight m ((2 : ℝ)⁻¹ • x) ≤ weight m x := by
      refine (mul_le_mul_of_nonneg_left hscale hr.le).trans_eq ?_
      dsimp only [r]
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero, one_mul]
    calc
      _ ≤ (1 - r) * (C * weight m x) + r * (s * (D * weight m ((2 : ℝ)⁻¹ • x))) := by gcongr; exact h x; exact ih _
      _ = ((1 - r) * C) * weight m x + (s * D) * (r * weight m ((2 : ℝ)⁻¹ • x)) := by ring
      _ ≤ _ := by
        conv_rhs => rw [← hEq, add_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hW (mul_nonneg hs.le hD))


private theorem local_solution_measurable {p σ δ : ℝ} {u : Spacetime n → ℝ} {u₁ : Space n → ℝ}
    (hu : GlobalWeakSolution σ δ p u₁ u) : AEStronglyMeasurable u (timeMeasure n) := by
  let K := fun i : ℕ ↦ Metric.closedBall (0 : Spacetime n) (i : ℝ)
  have he : ⋃ i, K i = univ := by
    ext z
    simp only [mem_iUnion, mem_univ, iff_true, K, Metric.mem_closedBall, dist_zero_right]
    exact exists_nat_ge ‖z‖
  have H (i : ℕ) : AEStronglyMeasurable u ((timeMeasure n).restrict (K i)) :=
    (hu.1 _ (isCompact_closedBall _ _)).1
  simpa only [he, Measure.restrict_univ] using AEStronglyMeasurable.iUnion H

private theorem solution_on_compact {p σ δ : ℝ} {u : Spacetime n → ℝ} {u₁ : Space n → ℝ}
    (hp : 1 < p) (hu : GlobalWeakSolution σ δ p u₁ u) {K : Set (Spacetime n)} (hK : IsCompact K) :
    IntegrableOn u K (timeMeasure n) := by
  have : IsFiniteMeasure ((timeMeasure n).restrict K) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (Measure.restrict_le_self (μ := (volume : Measure (Spacetime n))) (s := {z | 0 ≤ z.1}) K).trans_lt
      hK.measure_lt_top⟩
  exact (hu.1 K hK).integrable (ENNReal.one_le_ofReal.mpr hp.le)

private theorem time_local_multiplier_integrable {p σ δ a : ℝ} {u : Spacetime n → ℝ}
    {u₁ : Space n → ℝ} (hu : GlobalWeakSolution σ δ p u₁ u)
    (ha : a ∈ ({σ, 2 * δ, δ} : Finset ℝ))
    {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {U : ℝ} (hU : 0 ≤ U) :
    ∃ G : Spacetime n → ℝ, Integrable G (timeMeasure n) ∧
      ∀ z, |z.1| ≤ U → G z = u z * fractionalLaplacian a f z.2 := by
  let T := U + 1
  let e := dilate T (unitBump ℝ : ℝ → ℝ)
  have hT : 0 < T := by unfold T; linarith
  have he : ContDiff ℝ ∞ e := dilate_smooth (unitBump ℝ).contDiff T
  have hec : HasCompactSupport e := dilate_compact (unitBump ℝ).hasCompactSupport hT.ne'
  have heq (t : ℝ) (ht : |t| < T) : e t = 1 := by
    apply bump_one
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT), inv_mul_le_iff₀ hT]
    simpa using ht.le
  let ψ := fun z : Spacetime n ↦ e z.1 * f z.2
  obtain ⟨_, _, hσ, h2δ, _, _⟩ := hu.2 ψ (separable_smooth he hf) (separable_compact hec hc)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · refine ⟨_, hσ, fun z hz ↦ ?_⟩
    simp [ψ, heq _ (lt_of_le_of_lt hz (by unfold T; linarith))]
  · refine ⟨_, h2δ, fun z hz ↦ ?_⟩
    simp [ψ, heq _ (lt_of_le_of_lt hz (by unfold T; linarith))]
  · let e' := fun t ↦ t * e t
    have he' : ContDiff ℝ ∞ e' := contDiff_id.mul he
    have hec' : HasCompactSupport e' := hec.mul_left
    let ψ' := fun z : Spacetime n ↦ e' z.1 * f z.2
    obtain ⟨_, _, _, _, hδ, _⟩ := hu.2 ψ' (separable_smooth he' hf) (separable_compact hec' hc)
    refine ⟨_, hδ, fun z hz ↦ ?_⟩
    have hEq : e' =ᶠ[𝓝 z.1] id := by
      have hh : {t : ℝ | |t| < T} ∈ 𝓝 z.1 :=
        (isOpen_lt continuous_abs continuous_const).mem_nhds (lt_of_le_of_lt hz (by unfold T; linarith))
      filter_upwards [hh] with t ht
      simp [e', heq _ ht]
    have hder : deriv e' z.1 = 1 := hEq.deriv_eq.trans (by simp)
    have hψ (x : Space n) : timeDerivative ψ' (z.1, x) = deriv e' z.1 * f x :=
      separable_time he' (z.1, x)
    simp_rw [hψ, frac_const, hder, one_mul]

private theorem solution_weight_integrable {p σ δ a : ℝ} {u : Spacetime n → ℝ}
    {u₁ : Space n → ℝ} (hp : 1 < p) (hu : GlobalWeakSolution σ δ p u₁ u)
    (ha : a ∈ ({σ, 2 * δ, δ} : Finset ℝ))
    {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {m c : ℝ} (hm : 0 ≤ m) (hc0 : 0 < c)
    (h : ∀ x : Space n, 4 ≤ ‖x‖ → c * weight m x ≤ |fractionalLaplacian a f x|)
    {U : ℝ} (hU : 0 ≤ U) :
    IntegrableOn (fun z ↦ |u z| * weight m z.2) {z | |z.1| ≤ U} (timeMeasure n) := by
  obtain ⟨G, hG, hEq⟩ := time_local_multiplier_integrable hu ha hf hc hU
  let K := Metric.closedBall (0 : ℝ) U ×ˢ Metric.closedBall (0 : Space n) 4
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hI : Integrable (K.indicator fun z ↦ |u z|) (timeMeasure n) :=
    (integrable_indicator_iff hK.measurableSet).2 (solution_on_compact hp hu hK).abs
  refine ((hI.add (hG.abs.const_mul c⁻¹)).mono_measure Measure.restrict_le_self).mono'
    (?_ : AEStronglyMeasurable _ _) ?_
  · have hmeas : AEStronglyMeasurable (fun z ↦ |u z|) (timeMeasure n) := by
      simpa only [Real.norm_eq_abs] using (local_solution_measurable hu).norm
    exact (hmeas.mono_measure Measure.restrict_le_self).mul
      ((continuous_weight m).comp continuous_snd).aestronglyMeasurable
  ·
    refine (ae_restrict_iff' (measurableSet_le (by fun_prop) measurable_const)).2 ?_
    filter_upwards with z hz
    have hw : 0 ≤ weight m z.2 := (weight_pos _ _).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hw)]
    change |u z| * weight m z.2 ≤ K.indicator (fun z ↦ |u z|) z + c⁻¹ * |G z|
    by_cases hx : 4 ≤ ‖z.2‖
    · have H := mul_le_mul_of_nonneg_left (h z.2 hx) (abs_nonneg (u z))
      rw [hEq z hz, abs_mul]
      have h0 : 0 ≤ K.indicator (fun z ↦ |u z|) z := indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
      have H' := (le_inv_mul_iff₀ hc0).2 (show c * (|u z| * weight m z.2) ≤ _ by
        calc
          _ = |u z| * (c * weight m z.2) := by ring
          _ ≤ _ := H)
      exact H'.trans (le_add_of_nonneg_left h0)
    · have hKz : z ∈ K := by
        exact ⟨by simpa [Metric.mem_closedBall, Real.dist_eq] using hz,
          by simpa [Metric.mem_closedBall] using (le_of_not_ge hx)⟩
      rw [indicator_of_mem hKz]
      have hW : weight m z.2 ≤ 1 := by
        unfold weight
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z.2])
          (neg_nonpos.mpr hm)
      exact (mul_le_of_le_one_right (abs_nonneg _) hW).trans (le_add_of_nonneg_right (by positivity))

private theorem noninteger_parts {a : ℝ} (ha : 0 < a) (hn : ¬ ∃ k : ℕ, a = k) :
    ∃ k : ℕ, (k : ℝ) < a ∧ a < k + 1 := by
  refine ⟨⌊a⌋₊, lt_of_le_of_ne (Nat.floor_le ha.le) (fun h ↦ hn ⟨_, h.symm⟩), Nat.lt_floor_add_one a⟩

private theorem fractional_spatial {p σ δ : ℝ} {u : Spacetime n → ℝ} {u₁ : Space n → ℝ}
    (hp : 1 < p) (hσ : 2 * δ ≤ σ) (hδ : 0 < δ)
    (hu : GlobalWeakSolution σ δ p u₁ u)
    (he : ∃ a ∈ ({σ, 2 * δ, δ} : Finset ℝ), ¬ ∃ k : ℕ, a = k) :
    Nonempty (SpatialTests n p {σ, 2 * δ, δ} u) := by
  let A : Finset ℝ := {σ, 2 * δ, δ}
  let D := A.filter (fun a : ℝ ↦ ¬ ∃ k : ℕ, a = (k : ℝ))
  have hD : D.Nonempty := by
    obtain ⟨a, ha, hn⟩ := he
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hn⟩⟩
  let a₀ := D.min' hD
  have haD : a₀ ∈ D := Finset.min'_mem _ _
  have haA : a₀ ∈ A := (Finset.mem_filter.mp haD).1
  have hpos (a : ℝ) (ha : a ∈ A) : 0 < a := by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> linarith
  let m := (n : ℝ) + 2 * a₀
  have hm : (n : ℝ) < m := by unfold m; linarith [hpos a₀ haA]
  have hm0 : 0 < m := (Nat.cast_nonneg _).trans_lt hm
  let b := unitBump (Space n)
  have hbs : ContDiff ℝ ∞ (b : Space n → ℝ) := b.contDiff
  have hbc : HasCompactSupport (b : Space n → ℝ) := b.hasCompactSupport
  have hbB : tsupport (b : Space n → ℝ) ⊆ Metric.closedBall 0 2 := by rw [b.tsupport_eq]; rfl
  have hbi : 0 < ∫ y, b y := hbs.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := 0) hbc b.nonneg' (by simp [b, bump_one])
  have hk (a : ℝ) (ha : a ∈ A) (hn : ¬ ∃ k : ℕ, a = k) :=
    noninteger_parts (hpos a ha) hn
  obtain ⟨k₀, hk₀, hk₀'⟩ := hk a₀ haA (Finset.mem_filter.mp haD).2
  obtain ⟨c, _, hc, _, htail⟩ := fractional_weight_bounds hbs hbc hbB b.nonneg' hbi hk₀ hk₀'
  have H (a : ℝ) (ha : a ∈ A) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space n, |fractionalLaplacian a b x| ≤ C * weight m x := by
    obtain ⟨C, hC, HC⟩ := frac_bounded hbs hbc a
    have near (x : Space n) (hx : ‖x‖ ≤ 4) :
        |fractionalLaplacian a b x| ≤ (C * 5 ^ m) * weight m x := by
      have hw : (5 : ℝ) ^ (-m) ≤ weight m x :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hm0.le)
      have hd : (5 : ℝ) ^ m * 5 ^ (-m) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 5), add_neg_cancel, Real.rpow_zero]
      exact (HC x).trans (by
        calc
          C = (C * 5 ^ m) * 5 ^ (-m) := by rw [mul_assoc, hd, mul_one]
          _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity))
    by_cases h : ∃ k : ℕ, a = k
    · obtain ⟨k, rfl⟩ := h
      refine ⟨C * 5 ^ m, by positivity, fun x ↦ ?_⟩
      by_cases hx : ‖x‖ ≤ 4
      · exact near _ hx
      · have hb : x ∉ tsupport (b : Space n → ℝ) := by
          intro h
          have hh : ‖x‖ ≤ 2 := by simpa [Metric.mem_closedBall] using hbB h
          linarith
        rw [frac_nat_zero hbs hbc k hb, abs_zero]
        exact mul_nonneg (by positivity) (weight_pos m x).le
    · obtain ⟨k, hka, hak⟩ := hk a ha h
      obtain ⟨_, U, _, hU, hExt⟩ := fractional_weight_bounds hbs hbc hbB b.nonneg' hbi hka hak
      refine ⟨C * 5 ^ m + U, by positivity, fun x ↦ ?_⟩
      by_cases hx : ‖x‖ ≤ 4
      · exact (near _ hx).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hU.le)
          (weight_pos _ _).le)
      · have hmin : a₀ ≤ a := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨ha, h⟩)
        have hw : weight ((n : ℝ) + 2 * a) x ≤ weight m x := by
          unfold weight
          exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) (by unfold m; linarith)
        exact ((hExt x (le_of_not_ge hx)).2.trans (mul_le_mul_of_nonneg_left hw hU.le)).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (weight_pos _ _).le)
  have hSpread (a : ℝ) (ha : a ∈ A) : ∃ Q : ℝ, ∀ (N : ℕ) (x : Space n),
      |fractionalLaplacian a (spread (2 ^ (-m)) N) x| ≤ Q * weight m x := by
    obtain ⟨K, hK, HK⟩ := H a ha
    obtain ⟨Q, _, HQ⟩ := spread_frac_bound hm0 (hpos a ha) hK HK
    exact ⟨Q, HQ⟩
  obtain ⟨Q, hQ, HQ⟩ := finite_uniform_bound A (fun a Q ↦ ∀ (N : ℕ) (x : Space n),
      |fractionalLaplacian a (spread (2 ^ (-m)) N) x| ≤ Q * weight m x) hSpread
    (fun _ _ _ h hcd N x ↦ (hcd N x).trans (mul_le_mul_of_nonneg_right h (weight_pos _ _).le))
  let r : ℝ := 2 ^ (-m)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hm0)
  let f : ℕ → Space n → ℝ := spread r
  let w : Space n → ℝ := fun x ↦ 3 ^ m * weight m x
  let s : ℕ → Set (Space n) := fun j ↦ Metric.closedBall 0 (2 ^ j)
  let κ : ℝ := (1 - r) * r / 3 ^ m
  have hκ : 0 < κ := div_pos (mul_pos (sub_pos.mpr hr1) hr) (by positivity)
  have hw0 (x : Space n) : 0 ≤ w x := mul_nonneg (by positivity) (weight_pos _ _).le
  have hw1 (x : Space n) : weight m x ≤ w x :=
    le_mul_of_one_le_left (weight_pos _ _).le (Real.one_le_rpow (by norm_num) hm0.le)
  have hQw (a : ℝ) (ha : a ∈ A) (N : ℕ) (x : Space n) :
      |fractionalLaplacian a (f N) x| ≤ Q * w x :=
    (HQ a ha N x).trans (mul_le_mul_of_nonneg_left (hw1 x) (zero_le_one.trans hQ))
  let L : ℝ := κ ^ (-(1 / p))
  let C := Q + Q * L
  have hL : 0 ≤ L := Real.rpow_nonneg hκ.le _
  have hQL : 0 ≤ Q * L := mul_nonneg (zero_le_one.trans hQ) hL
  have hC : 1 ≤ C := hQ.trans (le_add_of_nonneg_right hQL)
  refine ⟨{
    f := f
    w := w
    s := s
    C := C
    C_one := hC
    smooth := spread_smooth r
    compact := spread_compact r
    nonneg := fun j x ↦ (spread_range hr.le hr1.le j x).1
    le_one := fun j x ↦ (spread_range hr.le hr1.le j x).2
    plateau := spread_plateau r
    positive := ⟨1 - r, sub_pos.mpr hr1, fun N ↦ by
      simpa using spread_dyadic_lower hr.le hr1.le (Nat.zero_le N) (0 : Space n) (by simp)⟩
    weight_integrable := (weight_integrable hm).const_mul _
    le_weight := spread_weight_upper hm0
    measurable_s := fun _ ↦ Metric.isClosed_closedBall.measurableSet
    nested := fun j ↦ Metric.closedBall_subset_closedBall (by
      simp only [pow_zero]; exact one_le_pow₀ (by norm_num))
    exhaust := fun x ↦ by simpa [s, Metric.mem_closedBall] using dyadic_exhaust x
    frac_le := fun a ha N x ↦ (hQw a ha N x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hQL) (hw0 x))
    frac_inside := ?_
    tail := ?_
  }⟩
  · intro a ha N x hx
    have hx' : ‖x‖ ≤ (2 : ℝ) ^ N := by simpa [s, Metric.mem_closedBall] using hx
    have hl : κ * w x ≤ f N x := by
      have h := spread_weight_lower hm0 N x hx'
      convert h using 1
      unfold κ w r
      field_simp
    let q := p / (p - 1)
    have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
    have hsum : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
    have h := Real.rpow_le_rpow (mul_nonneg hκ.le (hw0 x)) hl (by positivity : 0 ≤ 1 / p)
    rw [Real.mul_rpow hκ.le (hw0 x)] at h
    have hl' : w x ^ (1 / p) ≤ L * f N x ^ (1 / p) := by
      have h' := mul_le_mul_of_nonneg_left h hL
      unfold L at h'
      rw [← mul_assoc, ← Real.rpow_add hκ, neg_add_cancel, Real.rpow_zero, one_mul] at h'
      exact h'
    have hww : w x ≤ L * (f N x ^ (1 / p) * w x ^ (1 / q)) := by
      have h := mul_le_mul_of_nonneg_right hl' (Real.rpow_nonneg (hw0 x) (1 / q))
      rw [← Real.rpow_add' (hw0 x) (by rw [hsum]; norm_num), hsum, Real.rpow_one] at h
      simpa [mul_assoc] using h
    calc
      _ ≤ Q * w x := hQw a ha N x
      _ ≤ Q * (L * (f N x ^ (1 / p) * w x ^ (1 / q))) :=
        mul_le_mul_of_nonneg_left hww (zero_le_one.trans hQ)
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (zero_le_one.trans hQ))
        exact mul_nonneg (Real.rpow_nonneg (spread_range hr.le hr1.le _ _).1 _)
          (Real.rpow_nonneg (hw0 x) _)
  · intro R T hR hT
    have hI := solution_weight_integrable hp hu haA hbs hbc hm0.le hc
      (fun x hx ↦ (htail x hx).1) (show 0 ≤ 2 * T by positivity)
    let K : Set (Spacetime n) := {z | |z.1| ≤ 2 * T ∧ R⁻¹ • z.2 ∉ s 0}
    have hK : MeasurableSet K := by
      change MeasurableSet ({z : Spacetime n | |z.1| ≤ 2 * T} ∩
        (fun z : Spacetime n ↦ R⁻¹ • z.2) ⁻¹' (s 0)ᶜ)
      exact (measurableSet_le (by fun_prop) measurable_const).inter
        (Metric.isClosed_closedBall.measurableSet.compl.preimage (by fun_prop))
    change Integrable (K.indicator _) (timeMeasure n)
    rw [integrable_indicator_iff hK]
    have hum : AEStronglyMeasurable (fun z ↦ |u z|) (timeMeasure n) := by
      simpa only [Real.norm_eq_abs] using (local_solution_measurable hu).norm
    refine Integrable.mono' ((hI.mono_set (fun z hz ↦ hz.1)).const_mul (3 ^ m * R ^ m))
      ((hum.mono_measure Measure.restrict_le_self).mul
        ((continuous_const.mul (continuous_weight _)).comp (by fun_prop)).aestronglyMeasurable) ?_
    filter_upwards with z
    have hz0 : 0 ≤ w (R⁻¹ • z.2) := hw0 _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hz0)]
    unfold w
    have h := mul_le_mul_of_nonneg_left (weight_scale hm0.le hR z.2)
      (show 0 ≤ |u z| * 3 ^ m by positivity)
    simpa [mul_assoc, mul_comm, mul_left_comm] using h

end
end OMA.P_arxiv_2404_01544

open OMA.P_arxiv_2404_01544 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_01544.main := by
  classical
  intro n σ δ p u₁ _hσ hδ hδσ hn hp hpp hu₁ hpos
  rintro ⟨u, hu⟩
  have hσ : 2 * δ ≤ σ := by linarith
  apply subcritical_test hδ hσ hn hp hpp hu₁ hpos hu
  by_cases hi : ∀ a ∈ ({σ, 2 * δ, δ} : Finset ℝ), ∃ k : ℕ, a = k
  · exact Classical.choice (integer_spatial hp hσ hδ hi)
  · push Not at hi
    exact Classical.choice (fractional_spatial hp hσ hδ hu (by simpa only [not_exists, not_forall] using hi))
