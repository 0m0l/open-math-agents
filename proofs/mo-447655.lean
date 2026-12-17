import OMAStatements.S_mo_447655

namespace OMA.S_mo_447655

open Filter MeasureTheory Set
open scoped ContDiff Topology

private noncomputable def base (x : ℝ) : ℝ := Real.sinh (1-x)
private noncomputable def w (x : ℝ) : ℝ := Real.smoothTransition (4*x-1) * base x

private lemma base_deriv (x : ℝ) :
    deriv base x = -Real.cosh (1-x) := by
  have h := (Real.hasDerivAt_sinh (1-x)).comp x
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
  unfold base
  simpa [Function.comp_def] using h.deriv

private lemma base_deriv₂ (x : ℝ) :
    deriv (deriv base) x = base x := by
  have hd : deriv base = fun t => -Real.cosh (1-t) :=
    funext fun t => base_deriv t
  rw [hd]
  have h := ((Real.hasDerivAt_cosh (1-x)).comp x
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))).neg
  simpa [base, Function.comp_def] using h.deriv

private lemma w_smooth : ContDiff ℝ ∞ w := by
  unfold w base
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop)

private lemma left_eq (x : ℝ) (hx : x < 1/4) :
    w =ᶠ[𝓝 x] (fun _ => 0) := by
  filter_upwards [gt_mem_nhds hx] with t ht
  have ht' : t < (1 : ℝ)/4 := ht
  simp [w, Real.smoothTransition.zero_of_nonpos (show 4*t-1 ≤ 0 by linarith)]

private lemma right_eq (x : ℝ) (hx : 1/2 < x) : w =ᶠ[𝓝 x] base := by
  filter_upwards [lt_mem_nhds hx] with t ht
  have ht' : (1 : ℝ)/2 < t := ht
  simp [w, Real.smoothTransition.one_of_one_le (show 1 ≤ 4*t-1 by linarith)]

private lemma left_eq₂ (x : ℝ) (hx : x < 1/4) :
    deriv w =ᶠ[𝓝 x] deriv (fun _ => 0) := by
  filter_upwards [gt_mem_nhds hx] with t ht
  exact (left_eq t ht).deriv_eq

private lemma right_eq₂ (x : ℝ) (hx : 1/2 < x) :
    deriv w =ᶠ[𝓝 x] deriv base := by
  filter_upwards [lt_mem_nhds hx] with t ht
  exact (right_eq t ht).deriv_eq

private lemma w_one : w 1 = 0 := by simp [w, base]

private lemma dw_zero : deriv w 0 = 0 := by
  rw [(left_eq 0 (by norm_num)).deriv_eq]
  simp

private lemma dw_one : deriv w 1 = -1 := by
  rw [(right_eq 1 (by norm_num)).deriv_eq, base_deriv 1]
  simp

private lemma cont_dc : ContDiff ℝ ∞ (deriv w) :=
  (contDiff_infty_iff_deriv.mp w_smooth).2

private lemma cont_ddc : ContDiff ℝ ∞ (deriv (deriv w)) :=
  (contDiff_infty_iff_deriv.mp cont_dc).2

private lemma ae_local : ∀ᵐ x ∂localMeasure, x ∈ Ioc (0 : ℝ) 1 :=
  (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun _ hx => hx)

private lemma int_local {q : ℝ → ℝ} (hq : Continuous q) :
    Integrable q localMeasure :=
  hq.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma profile_of_deriv {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hv1 : v 1 = 0)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    profile (deriv v) x = v x := by
  have hs : Ioc (0 : ℝ) 1 ∩ Ioi x = Ioc x 1 := by
    ext y
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hx.trans_lt h.1, h.2⟩, h.1⟩⟩
  have hf : (∫ t in x..1, deriv v t) = v 1 - v x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => ((contDiff_infty_iff_deriv.mp hv).1 t).hasDerivAt)
      ((contDiff_infty_iff_deriv.mp hv).2.continuous.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hx'] at hf
  rw [profile, if_pos hx', localMeasure, Measure.restrict_restrict measurableSet_Ioi,
    inter_comm, hs, hf, hv1]
  ring

private lemma profile_left (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    profile (deriv w) x = w x :=
  profile_of_deriv w_smooth w_one x hx hx'

private lemma mixed_weak_derivative : HasMixedWeakDerivative (profile (deriv w)) (deriv w) := by
  intro φ hs hz
  have hd := contDiff_infty_iff_deriv.mp hs
  have hφ0 : φ 0 = 0 := hz 0 (by simp)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1)
    w_smooth.continuous.continuousOn hs.continuous.continuousOn
    (fun x _ => ((contDiff_infty_iff_deriv.mp w_smooth).1 x).hasDerivAt)
    (fun x _ => (hd.1 x).hasDerivAt) (cont_dc.continuous.intervalIntegrable _ _)
    (hd.2.continuous.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
  simp only [w_one, hφ0, zero_mul, mul_zero, sub_zero, zero_sub] at h
  calc
    (∫ x, profile (deriv w) x * deriv φ x ∂localMeasure) =
        ∫ x, w x * deriv φ x ∂localMeasure := by
          apply integral_congr_ae
          filter_upwards [ae_local] with x hx
          rw [profile_left x hx.1.le hx.2]
    _ = -(∫ x, deriv w x * φ x ∂localMeasure) := h

private noncomputable def cutGrad (n : ℕ) (x : ℝ) : ℝ :=
  Real.smoothTransition ((n : ℝ) * (1 - x)) * deriv w x

private lemma cutGrad_smooth (n : ℕ) : ContDiff ℝ ∞ (cutGrad n) := by
  unfold cutGrad
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul cont_dc

private lemma cutGrad_zero (n : ℕ) (x : ℝ) (hx : 1 ≤ x) : cutGrad n x = 0 := by
  simp [cutGrad, Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg n) (sub_nonpos.mpr hx))]

private lemma cutGrad_eventually (x : ℝ) (hx : x < 1) :
    ∀ᶠ n : ℕ in atTop, cutGrad n x = deriv w x := by
  have hp : 0 < 1 - x := sub_pos.mpr hx
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / (1 - x))
  filter_upwards [eventually_ge_atTop N] with n hn
  have h : 1 ≤ (n : ℝ) * (1 - x) :=
    (div_le_iff₀ hp).mp (hN.trans (Nat.cast_le.mpr hn))
  simp [cutGrad, Real.smoothTransition.one_of_one_le h]

private lemma cutGrad_error (n : ℕ) (x : ℝ) :
    |cutGrad n x - deriv w x| ≤ |deriv w x| := by
  let a := Real.smoothTransition ((n : ℝ) * (1 - x))
  have h0 : 0 ≤ a := Real.smoothTransition.nonneg _
  have h1 : a ≤ 1 := Real.smoothTransition.le_one _
  change |a * deriv w x - deriv w x| ≤ _
  rw [← sub_one_mul, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)

private noncomputable def approx (n : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..x, cutGrad n t

private lemma approx_zero (n : ℕ) (x : ℝ) (hx : 1 ≤ x) : approx n x = 0 := by
  unfold approx
  calc
    (∫ t in (1 : ℝ)..x, cutGrad n t) = ∫ _ in (1 : ℝ)..x, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hx] at ht
      exact cutGrad_zero n t ht.1
    _ = 0 := intervalIntegral.integral_zero

private lemma approx_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (approx n) (cutGrad n x) x := by
  have hc := (cutGrad_smooth n).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private lemma approx_deriv (n : ℕ) : deriv (approx n) = cutGrad n :=
  funext fun x => (approx_hasDerivAt n x).deriv

private lemma approx_smooth (n : ℕ) : ContDiff ℝ ∞ (approx n) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (approx_hasDerivAt n x).differentiableAt, ?_⟩
  rw [approx_deriv]
  exact cutGrad_smooth n

private lemma approx_value_bound (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 2) :
    |approx n x - profile (deriv w) x| ≤
      ∫ t, |cutGrad n t - deriv w t| ∂localMeasure := by
  have hd : Continuous (fun t => cutGrad n t - deriv w t) :=
    (cutGrad_smooth n).continuous.sub cont_dc.continuous
  by_cases hx' : x ≤ 1
  · rw [← profile_of_deriv (approx_smooth n) (approx_zero n 1 le_rfl) x hx.1 hx', approx_deriv]
    have he : profile (cutGrad n) x - profile (deriv w) x =
        -(∫ t in Ioi x, (cutGrad n t - deriv w t) ∂localMeasure) := by
      simp only [profile, if_pos hx']
      rw [integral_sub (int_local (cutGrad_smooth n).continuous).integrableOn
        (int_local cont_dc.continuous).integrableOn]
      ring
    rw [he, abs_neg]
    calc
      |∫ t in Ioi x, (cutGrad n t - deriv w t) ∂localMeasure| ≤
          ∫ t in Ioi x, |cutGrad n t - deriv w t| ∂localMeasure := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := localMeasure.restrict (Ioi x))
                (fun t => cutGrad n t - deriv w t)
      _ ≤ ∫ t, |cutGrad n t - deriv w t| ∂localMeasure :=
        setIntegral_le_integral (int_local hd.abs) (ae_of_all _ fun t => abs_nonneg _)
  · rw [approx_zero n x (le_of_lt (lt_of_not_ge hx')), profile, if_neg hx', sub_zero, abs_zero]
    exact integral_nonneg fun t => abs_nonneg _

private lemma mixed_approximation : HasMixedApproximation (profile (deriv w)) (deriv w) := by
  have ha : ∀ᵐ x ∂localMeasure, x ∈ Ioo (0 : ℝ) 1 := by
    rw [localMeasure, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  have hd (n : ℕ) : Continuous (fun t => cutGrad n t - deriv w t) :=
    (cutGrad_smooth n).continuous.sub cont_dc.continuous
  have hL1 : Tendsto (fun n => ∫ x, |cutGrad n x - deriv w x| ∂localMeasure) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (F := fun n x => |cutGrad n x - deriv w x|) (f := fun _ : ℝ => (0 : ℝ))
      (fun x => |deriv w x|) (fun n => (hd n).abs.aestronglyMeasurable)
      (int_local cont_dc.continuous.abs)
      (fun n => ae_of_all _ fun x => by
        simpa only [Real.norm_eq_abs, abs_abs] using cutGrad_error n x)
      (by
        filter_upwards [ha] with x hx
        apply tendsto_const_nhds.congr'
        filter_upwards [cutGrad_eventually x hx.2] with n hn
        simp [hn])
  have hL2 : Tendsto (fun n => ∫ x, (cutGrad n x - deriv w x) ^ 2 ∂localMeasure)
      atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (F := fun n x => (cutGrad n x - deriv w x) ^ 2) (f := fun _ : ℝ => (0 : ℝ))
      (fun x => (deriv w x) ^ 2) (fun n => ((hd n).pow 2).aestronglyMeasurable)
      (int_local (cont_dc.continuous.pow 2))
      (fun n => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (cutGrad_error n x) 2)
      (by
        filter_upwards [ha] with x hx
        apply tendsto_const_nhds.congr'
        filter_upwards [cutGrad_eventually x hx.2] with n hn
        simp [hn])
  intro ε hε
  obtain ⟨n, hn₁, hn₂⟩ := (((tendsto_order.1 hL1).2 ε hε).and
    ((tendsto_order.1 hL2).2 ε hε)).exists
  refine ⟨approx n, approx_smooth n, approx_zero n, ?_, ?_⟩
  · intro x hx
    exact (approx_value_bound n x hx).trans_lt hn₁
  · rwa [approx_deriv]

private lemma integral_triangle (h : ℝ → ℝ) (hh : Integrable h localMeasure) :
    (∫ x, deriv w x * h x ∂localMeasure) =
      -(∫ t, deriv (deriv w) t * profile h t ∂localMeasure) := by
  let q := deriv (deriv w)
  have hqi : Integrable q localMeasure := int_local cont_ddc.continuous
  let K : ℝ → ℝ → ℝ := fun x t => if t < x then h x * q t else 0
  have hi : Integrable (Function.uncurry K) (localMeasure.prod localMeasure) := by
    have hk : Function.uncurry K =
        {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p => h p.1 * q p.2) := by
      ext p
      by_cases hp : p.2 < p.1 <;> simp [K, Function.uncurry, Set.indicator, hp]
    rw [hk]
    exact (hh.mul_prod hqi).indicator (measurableSet_lt measurable_snd measurable_fst)
  have hfirst : (∫ x, (∫ t, K x t ∂localMeasure) ∂localMeasure) =
      ∫ x, deriv w x * h x ∂localMeasure := by
    apply integral_congr_ae
    filter_upwards [ae_local] with x hx
    have hs : Ioc (0 : ℝ) 1 ∩ Iio x = Ioo 0 x := by
      ext y
      simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      exact ⟨fun ht => ⟨ht.1.1, ht.2⟩, fun ht =>
        ⟨⟨ht.1, ht.2.le.trans hx.2⟩, ht.2⟩⟩
    have hk : K x = (Iio x).indicator (fun t => h x * q t) := rfl
    have hf : (∫ t in (0 : ℝ)..x, q t) = deriv w x - deriv w 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => ((contDiff_infty_iff_deriv.mp cont_dc).1 t).hasDerivAt)
        (cont_ddc.continuous.intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le hx.1.le] at hf
    rw [hk, integral_indicator measurableSet_Iio, localMeasure,
      Measure.restrict_restrict measurableSet_Iio, inter_comm, hs, integral_const_mul,
      setIntegral_congr_set Ioo_ae_eq_Ioc, hf, dw_zero, sub_zero, mul_comm]
  have hsecond : (∫ t, (∫ x, K x t ∂localMeasure) ∂localMeasure) =
      -(∫ t, q t * profile h t ∂localMeasure) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_local] with t ht
    have hk : (fun x => K x t) = (Ioi t).indicator (fun x => h x * q t) := rfl
    rw [hk, integral_indicator measurableSet_Ioi, integral_mul_const, profile, if_pos ht.2]
    ring
  rw [← hfirst, integral_integral_swap hi, hsecond]

private theorem result : type_of% @main := by
  let f : ℝ → ℝ := fun x => w x - deriv (deriv w) x
  have hf0 : ∀ x ∉ Ico (0 : ℝ) 1, f x = 0 := by
    intro x hx
    change w x - deriv (deriv w) x = 0
    by_cases h : x < 1/4
    · rw [(left_eq x h).eq_of_nhds, (left_eq₂ x h).deriv_eq]
      simp
    · have hr : 1/2 < x := by
        by_contra! hh
        exact hx ⟨by linarith, by linarith⟩
      rw [(right_eq x hr).eq_of_nhds, (right_eq₂ x hr).deriv_eq, base_deriv₂, sub_self]
  let u : ℝ → ℝ := fun x => if x ≤ 1 then w x else 0
  have hu : Continuous u := by
    apply Continuous.if_le w_smooth.continuous continuous_const continuous_id continuous_const
    intro x hx
    change x = 1 at hx
    rw [hx, w_one]
  have heq : EqOn (profile (deriv w)) u (Icc 0 2) := by
    intro x hx
    by_cases h : x ≤ 1
    · simpa [u, h] using profile_left x hx.1 h
    · simp [u, profile, h]
  have hp : ContinuousOn (profile (deriv w)) (Icc 0 2) :=
    hu.continuousOn.congr heq
  have hcompact : HasCompactSupport f := HasCompactSupport.intro isCompact_Icc
    (fun x hx => hf0 x (fun h => hx ⟨h.1, h.2.le⟩))
  refine ⟨f, deriv w, w_smooth.sub cont_ddc, hcompact,
    hf0, ⟨int_local cont_dc.continuous, int_local (cont_dc.continuous.pow 2)⟩, hp,
    mixed_weak_derivative, mixed_approximation, ?_, ?_⟩
  · intro h hh
    have hrewrite :
        (∫ t, (profile (deriv w) t - f t) * profile h t ∂localMeasure) =
          ∫ t, deriv (deriv w) t * profile h t ∂localMeasure := by
      apply integral_congr_ae
      filter_upwards [ae_local] with t ht
      rw [profile_left t ht.1.le ht.2]
      dsimp [f]
      ring
    rw [hrewrite, integral_triangle h hh.1, neg_add_cancel]
  · rintro ⟨v, hv, hvu⟩
    have happ : EqOn v (profile (deriv w)) (Ioo (0 : ℝ) 2) :=
      Measure.eqOn_Ioo_of_ae_eq (volume : Measure ℝ) hvu hv.continuousOn
        (hp.mono Ioo_subset_Icc_self)
    have hvd : HasDerivAt v (deriv v 1) 1 :=
      ((hv.differentiableOn (by norm_num)) 1 (by norm_num : (1 : ℝ) ∈ Ioo 0 2)
        |>.differentiableAt (isOpen_Ioo.mem_nhds (by norm_num : (1 : ℝ) ∈ Ioo 0 2))).hasDerivAt
    have hL : HasDerivWithinAt v (-1) (Icc (1/2) 1) 1 := by
      have hw := ((contDiff_infty_iff_deriv.mp w_smooth).1 1).hasDerivAt
      rw [dw_one] at hw
      refine hw.hasDerivWithinAt.congr_of_mem (fun x hx => ?_) (by norm_num)
      rw [happ (show x ∈ Ioo 0 2 from ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
      exact profile_left x (by linarith [hx.1]) hx.2
    have hR : HasDerivWithinAt v 0 (Icc 1 (3/2)) 1 := by
      refine (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_mem
        (fun x hx => ?_) (by norm_num)
      rw [happ (show x ∈ Ioo 0 2 from ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
      rcases eq_or_lt_of_le hx.1 with he | he
      · rw [← he, profile_left 1 (by norm_num) le_rfl, w_one]
      · simp [profile, not_le.mpr he]
    have hl := hL.derivWithin
      (uniqueDiffOn_Icc (by norm_num : (1/2 : ℝ) < 1) 1 (by norm_num))
    have hr := hR.derivWithin
      (uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 3/2) 1 (by norm_num))
    rw [hvd.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (by norm_num : (1/2 : ℝ) < 1) 1 (by norm_num))] at hl
    rw [hvd.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 3/2) 1 (by norm_num))] at hr
    linarith

end OMA.S_mo_447655

theorem OMA.solution : type_of% @OMA.S_mo_447655.main := OMA.S_mo_447655.result
