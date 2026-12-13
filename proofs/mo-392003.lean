import OMAStatements.S_mo_392003

open Filter Topology MeasureTheory Set
open scoped ContDiff

namespace OMA.Sol392003

lemma flux_eq (T lam : ℝ) (θ y g : ℝ → ℝ)
    (hF : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => θ s * g s) (-(lam * θ t * y t)) t)
    (hflux : Tendsto (fun t => θ t * g t) (𝓝[>] 0) (𝓝 0))
    (hint : IntegrableOn (fun t => θ t * y t) (Ioo 0 T)) :
    ∀ t ∈ Ioo 0 T, θ t * g t = -(lam * ∫ x in (0:ℝ)..t, θ x * y x) := by
  intro t ht
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
  have hderiv : ∀ x ∈ Ioo 0 t, HasDerivAt (fun s => θ s * g s) (-(lam * θ x * y x)) x :=
    fun x hx => hF x (hsub hx)
  have hfb : Tendsto (fun s => θ s * g s) (𝓝[<] t) (𝓝 (θ t * g t)) :=
    (hF t ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hii : IntervalIntegrable (fun x => θ x * y x) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
    exact hint.mono_set (fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 ht.2⟩)
  have hii' : IntervalIntegrable (fun x => -(lam * θ x * y x)) volume 0 t := by
    have e : (fun x => -(lam * θ x * y x)) = -(fun x => lam * (θ x * y x)) := by
      funext x; simp only [Pi.neg_apply]; ring
    rw [e]; exact (hii.const_mul lam).neg
  have hmain := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (f' := fun x => -(lam * θ x * y x)) ht.1 hderiv hii' hflux hfb
  have e2 : ∫ x in (0:ℝ)..t, -(lam * θ x * y x) = -(lam * ∫ x in (0:ℝ)..t, θ x * y x) := by
    rw [intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    congr 1
    congr 1
    funext x; ring
  rw [e2, sub_zero] at hmain
  exact hmain.symm

lemma flux_of_ybound (a lam t0 C b : ℝ) (hlam : 0 ≤ lam) (hC : 0 ≤ C) (hba : b ≤ a)
    (θ y g : ℝ → ℝ)
    (hθ : ∀ t ∈ Ioc 0 t0, t ^ a / 2 ≤ θ t ∧ θ t ≤ 2 * t ^ a)
    (hFeq : ∀ t ∈ Ioc 0 t0, θ t * g t = -(lam * ∫ x in (0:ℝ)..t, θ x * y x))
    (hbound : ∀ t ∈ Ioc 0 t0, |y t| ≤ C * t ^ (-b)) :
    ∀ t ∈ Ioc 0 t0, |θ t * g t| ≤ 2 * lam * C * t ^ (a + 1 - b) := by
  intro t ht
  have htpos : 0 < t := ht.1
  have hab : 0 ≤ a - b := sub_nonneg.mpr hba
  have hpoint : ∀ x ∈ Set.uIoc (0 : ℝ) t, ‖θ x * y x‖ ≤ 2 * C * t ^ (a - b) := by
    intro x hx
    rw [uIoc_of_le htpos.le] at hx
    have hx0 : 0 < x := hx.1
    have hxt0 : x ∈ Ioc 0 t0 := ⟨hx.1, hx.2.trans ht.2⟩
    have hθx := hθ x hxt0
    have hθpos : 0 ≤ θ x := by
      have hp : 0 < x ^ a := Real.rpow_pos_of_pos hx0 a
      linarith [hθx.1]
    calc
      ‖θ x * y x‖ = θ x * |y x| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hθpos]
      _ ≤ (2 * x ^ a) * (C * x ^ (-b)) :=
        mul_le_mul hθx.2 (hbound x hxt0) (abs_nonneg _) (by positivity)
      _ = 2 * C * x ^ (a - b) := by
        rw [sub_eq_add_neg, Real.rpow_add hx0]
        ring
      _ ≤ 2 * C * t ^ (a - b) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0.le hx.2 hab) (by positivity)
  have hint : |∫ x in (0 : ℝ)..t, θ x * y x| ≤ 2 * C * t ^ (a - b) * t := by
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos htpos] using
      intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  rw [hFeq t ht, abs_neg, abs_mul, abs_of_nonneg hlam]
  calc
    lam * |∫ x in (0 : ℝ)..t, θ x * y x| ≤
        lam * (2 * C * t ^ (a - b) * t) := mul_le_mul_of_nonneg_left hint hlam
    _ = 2 * lam * C * t ^ (a + 1 - b) := by
      have he : a + 1 - b = (a - b) + 1 := by ring
      rw [he, Real.rpow_add htpos, Real.rpow_one]
      ring

lemma ybound_of_flux (a t0 D b T : ℝ) (ht0 : 0 < t0) (hT : t0 < T) (hD : 0 ≤ D)
    (θ y g : ℝ → ℝ)
    (hθ : ∀ t ∈ Ioc 0 t0, t ^ a / 2 ≤ θ t ∧ θ t ≤ 2 * t ^ a)
    (hy : ∀ t ∈ Ioo 0 T, HasDerivAt y (g t) t)
    (hflux : ∀ t ∈ Ioc 0 t0, |θ t * g t| ≤ D * t ^ (a + 1 - b)) :
    ∃ C ≥ 0, ∀ t ∈ Ioc 0 t0, |y t| ≤ C * t ^ (-(max (b - 1) 0)) := by
  let p : ℝ := max (1 - b) 0
  let q : ℝ := max (b - 1) 0
  have hp : 0 ≤ p := le_max_right _ _
  have hq : 0 ≤ q := le_max_right _ _
  have he : 1 - b = p + -q := by
    dsimp [p, q]
    rcases le_total b 1 with hb | hb
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  have hg : ∀ r ∈ Ioc 0 t0, |g r| ≤ 2 * D * r ^ (1 - b) := by
    intro r hr
    have hra : 0 < r ^ a := Real.rpow_pos_of_pos hr.1 a
    have hθr := (hθ r hr).1
    have hθpos : 0 < θ r := by linarith
    have hf := hflux r hr
    have hpow : r ^ (a + 1 - b) = r ^ a * r ^ (1 - b) := by
      rw [← Real.rpow_add hr.1]
      congr 1
      ring
    rw [abs_mul, abs_of_pos hθpos, hpow] at hf
    have hm := mul_le_mul_of_nonneg_right hθr (abs_nonneg (g r))
    apply (mul_le_mul_iff_right₀ hra).mp
    nlinarith
  let K : ℝ := 2 * D * t0 ^ p
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨|y t0| * t0 ^ q + K * t0, by positivity, ?_⟩
  intro t ht
  have htq : 0 ≤ t ^ (-q) := Real.rpow_nonneg ht.1.le _
  have hseg : ∀ r ∈ Icc t t0, |g r| ≤ K * t ^ (-q) := by
    intro r hr
    have hrpos : 0 < r := lt_of_lt_of_le ht.1 hr.1
    have hpos := Real.rpow_le_rpow hrpos.le hr.2 hp
    have hneg := Real.rpow_le_rpow_of_nonpos ht.1 hr.1 (neg_nonpos.mpr hq)
    calc
      |g r| ≤ 2 * D * r ^ (1 - b) := hg r ⟨hrpos, hr.2⟩
      _ = 2 * D * (r ^ p * r ^ (-q)) := by rw [he, Real.rpow_add hrpos]
      _ ≤ 2 * D * (t0 ^ p * t ^ (-q)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hpos hneg (Real.rpow_nonneg hrpos.le _) (Real.rpow_nonneg ht0.le _))
          (by positivity)
      _ = K * t ^ (-q) := by dsimp [K]; ring
  have hdiff : |y t0 - y t| ≤ (K * t ^ (-q)) * (t0 - t) := by
    have hd : ∀ r ∈ Icc t t0, HasDerivWithinAt y (g r) (Icc t t0) r := by
      intro r hr
      exact (hy r ⟨lt_of_lt_of_le ht.1 hr.1, lt_of_le_of_lt hr.2 hT⟩).hasDerivWithinAt
    have hb : ∀ r ∈ Ico t t0, ‖g r‖ ≤ K * t ^ (-q) := by
      intro r hr
      simpa only [Real.norm_eq_abs] using hseg r ⟨hr.1, hr.2.le⟩
    simpa only [Real.norm_eq_abs] using
      norm_image_sub_le_of_norm_deriv_le_segment' hd hb t0 ⟨ht.2, le_rfl⟩
  have hone : 1 ≤ t0 ^ q * t ^ (-q) := by
    have hm := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.1.le ht.2 hq) htq
    have hid : t ^ q * t ^ (-q) = 1 := by
      rw [← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero]
    rwa [hid] at hm
  have hanchor : |y t0| ≤ (|y t0| * t0 ^ q) * t ^ (-q) := by
    have hm := mul_le_mul_of_nonneg_left hone (abs_nonneg (y t0))
    nlinarith
  have hlen : (K * t ^ (-q)) * (t0 - t) ≤ (K * t0) * t ^ (-q) := by
    have hm := mul_le_mul_of_nonneg_left (show t0 - t ≤ t0 by linarith [ht.1])
      (mul_nonneg hK htq)
    nlinarith
  have htri : |y t| ≤ |y t0| + |y t0 - y t| := by
    have hh := abs_add_le (y t0) (y t - y t0)
    rw [show y t0 + (y t - y t0) = y t by ring, abs_sub_comm (y t) (y t0)] at hh
    exact hh
  change |y t| ≤ (|y t0| * t0 ^ q + K * t0) * t ^ (-q)
  nlinarith

lemma y_bounded (a lam t0 T : ℝ) (ha : 0 < a) (hlam : 0 ≤ lam) (ht0 : 0 < t0) (hT : t0 < T)
    (θ y g : ℝ → ℝ)
    (hθ : ∀ t ∈ Ioc 0 t0, t ^ a / 2 ≤ θ t ∧ θ t ≤ 2 * t ^ a)
    (hy : ∀ t ∈ Ioo 0 T, HasDerivAt y (g t) t)
    (hFeq : ∀ t ∈ Ioc 0 t0, θ t * g t = -(lam * ∫ x in (0:ℝ)..t, θ x * y x))
    (K : ℝ) (hK : ∀ t ∈ Ioc 0 t0, |∫ x in (0:ℝ)..t, θ x * y x| ≤ K) :
    ∃ C ≥ 0, ∀ t ∈ Ioc 0 t0, |y t| ≤ C := by
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK t0 ⟨ht0, le_refl _⟩)
  have h0 : ∀ t ∈ Ioc 0 t0, |θ t * g t| ≤ (lam * K) * t ^ (a + 1 - (a + 1)) := by
    intro t ht
    rw [sub_self, Real.rpow_zero, mul_one, hFeq t ht, abs_neg, abs_mul, abs_of_nonneg hlam]
    exact mul_le_mul_of_nonneg_left (hK t ht) hlam
  obtain ⟨C0, hC0, hb0⟩ := ybound_of_flux a t0 (lam * K) (a + 1) T ht0 hT
    (mul_nonneg hlam hK0) θ y g hθ hy h0
  have key : ∀ n : ℕ, ∃ C ≥ 0, ∀ t ∈ Ioc 0 t0, |y t| ≤ C * t ^ (-(max (a - n) 0)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨C0, hC0, ?_⟩
      intro t ht
      simpa using hb0 t ht
    | succ n ih =>
      obtain ⟨C, hC, hb⟩ := ih
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have hba : max (a - n) 0 ≤ a := max_le (by linarith) ha.le
      have hfl := flux_of_ybound a lam t0 C (max (a - n) 0) hlam hC hba θ y g hθ hFeq hb
      obtain ⟨C', hC', hb'⟩ := ybound_of_flux a t0 (2 * lam * C) (max (a - n) 0) T ht0 hT
        (by positivity) θ y g hθ hy hfl
      refine ⟨C', hC', ?_⟩
      intro t ht
      have hm : max (max (a - n) 0 - 1) 0 = max (a - ((n + 1 : ℕ) : ℝ)) 0 := by
        push_cast
        rcases le_total (a - n) 0 with h | h
        · rw [max_eq_right h, max_eq_right (show (0:ℝ) - 1 ≤ 0 by norm_num),
            max_eq_right (show a - ((n:ℝ) + 1) ≤ 0 by linarith)]
        · rw [max_eq_left h]
          congr 1
          ring
      rw [← hm]
      exact hb' t ht
  obtain ⟨C, hC, hb⟩ := key ⌈a⌉₊
  refine ⟨C, hC, ?_⟩
  intro t ht
  have h1 : max (a - (⌈a⌉₊ : ℝ)) 0 = 0 := max_eq_right (by linarith [Nat.le_ceil a])
  have h2 := hb t ht
  rwa [h1, neg_zero, Real.rpow_zero, mul_one] at h2

lemma int_bound (t0 : ℝ) (f : ℝ → ℝ) (hf : IntegrableOn f (Ioc 0 t0)) :
    ∃ K, ∀ t ∈ Ioc 0 t0, |∫ x in (0:ℝ)..t, f x| ≤ K := by
  refine ⟨∫ x in Ioc 0 t0, |f x|, fun t ht => ?_⟩
  rw [intervalIntegral.integral_of_le ht.1.le]
  calc |∫ x in Ioc 0 t, f x| ≤ ∫ x in Ioc 0 t, |f x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in Ioc 0 t0, |f x| := by
      apply setIntegral_mono_set hf.abs
      · exact ae_of_all _ (fun x => abs_nonneg (f x))
      · exact (Ioc_subset_Ioc_right ht.2).eventuallyLE

lemma g_small (a lam t0 C : ℝ) (hlam : 0 ≤ lam) (hC : 0 ≤ C) (ha : 0 < a)
    (θ y g : ℝ → ℝ)
    (hθ : ∀ t ∈ Ioc 0 t0, t ^ a / 2 ≤ θ t ∧ θ t ≤ 2 * t ^ a)
    (hFeq : ∀ t ∈ Ioc 0 t0, θ t * g t = -(lam * ∫ x in (0:ℝ)..t, θ x * y x))
    (hbdd : ∀ t ∈ Ioc 0 t0, |y t| ≤ C) :
    ∀ t ∈ Ioc 0 t0, |g t| ≤ 4 * lam * C * t := by
  intro t ht
  have hb : ∀ s ∈ Ioc 0 t0, |y s| ≤ C * s ^ (-(0:ℝ)) := by
    intro s hs
    rw [neg_zero, Real.rpow_zero, mul_one]
    exact hbdd s hs
  have hfl := flux_of_ybound a lam t0 C 0 hlam hC ha.le θ y g hθ hFeq hb t ht
  rw [sub_zero, Real.rpow_add_one ht.1.ne'] at hfl
  have hta : 0 < t ^ a := Real.rpow_pos_of_pos ht.1 a
  have hθl := (hθ t ht).1
  have hθpos : 0 < θ t := lt_of_lt_of_le (by positivity) hθl
  rw [abs_mul, abs_of_pos hθpos] at hfl
  have h1 : t ^ a / 2 * |g t| ≤ 2 * lam * C * (t ^ a * t) :=
    le_trans (mul_le_mul_of_nonneg_right hθl (abs_nonneg _)) hfl
  rw [← not_lt]
  intro hcon
  have h2 : t ^ a * (4 * lam * C * t) < t ^ a * |g t| := mul_lt_mul_of_pos_left hcon hta
  nlinarith

lemma y_limit (t0 T K : ℝ) (ht0 : 0 < t0) (hT : t0 < T) (y g : ℝ → ℝ)
    (hy : ∀ t ∈ Ioo 0 T, HasDerivAt y (g t) t) (hg : ContinuousOn g (Ioo 0 T))
    (hK : ∀ t ∈ Ioc 0 t0, |g t| ≤ K) :
    ∃ L, Tendsto y (𝓝[>] 0) (𝓝 L) := by
  have hgc : ContinuousOn g (Ioc 0 t0) := hg.mono (by
    intro x hx
    exact ⟨hx.1, lt_of_le_of_lt hx.2 hT⟩)
  have hi : IntegrableOn g (Ioc 0 t0) := by
    refine (integrableOn_const (C := K) (s := Ioc 0 t0)
      (μ := volume) measure_Ioc_lt_top.ne).mono' (hgc.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simpa only [Real.norm_eq_abs] using hK x hx
  have hic : IntegrableOn g (uIcc 0 t0) := by
    rw [uIcc_of_le ht0.le]
    exact (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hi
  have hc := intervalIntegral.continuousOn_primitive_interval_left hic
  have hc0 : Tendsto (fun x => ∫ t in x..t0, g t) (𝓝[>] 0)
      (𝓝 (∫ t in (0:ℝ)..t0, g t)) := by
    have hh := (hc 0 left_mem_uIcc).mono
      (show Ioo 0 t0 ⊆ uIcc 0 t0 from by
        rw [uIcc_of_le ht0.le]
        exact Ioo_subset_Icc_self)
    rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT ht0] at hh
    exact hh
  refine ⟨y t0 - ∫ t in (0:ℝ)..t0, g t, ?_⟩
  have heq : ∀ᶠ t in 𝓝[>] (0:ℝ),
      y t0 - (∫ x in t..t0, g x) = y t := by
    filter_upwards [Ioo_mem_nhdsGT ht0] with t ht
    have hs : uIcc t t0 ⊆ Ioo 0 T := by
      rw [uIcc_of_le ht.2.le]
      intro x hx
      exact ⟨lt_of_lt_of_le ht.1 hx.1, lt_of_le_of_lt hx.2 hT⟩
    have hd : ∀ x ∈ uIcc t t0, HasDerivAt y (g x) x :=
      fun x hx => hy x (hs hx)
    have hj : IntervalIntegrable g volume t t0 :=
      (hg.mono hs).intervalIntegrable
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hj
    linarith
  exact (tendsto_const_nhds.sub hc0).congr' heq

lemma choose_t0 (a T : ℝ) (hT : 0 < T) (θ : ℝ → ℝ)
    (hθlim : Tendsto (fun t => θ t / t ^ a) (𝓝[>] 0) (𝓝 1)) :
    ∃ t0, 0 < t0 ∧ 2 * t0 < T ∧ ∀ t ∈ Ioc 0 (2 * t0), t ^ a / 2 ≤ θ t ∧ θ t ≤ 2 * t ^ a := by
  have hev := hθlim.eventually (Ioo_mem_nhds (by norm_num : (1:ℝ) / 2 < 1) (by norm_num : (1:ℝ) < 2))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hu0 : 0 < u := hu
  have hpos : 0 < min u T := lt_min hu0 hT
  have hmin1 := min_le_left u T
  have hmin2 := min_le_right u T
  refine ⟨min u T / 4, by positivity, by linarith, ?_⟩
  intro t ht
  have htu : t ∈ Ioo 0 u := ⟨ht.1, by linarith [ht.2]⟩
  have h : θ t / t ^ a ∈ Ioo ((1:ℝ) / 2) 2 := hsub htu
  have hta : 0 < t ^ a := Real.rpow_pos_of_pos ht.1 a
  obtain ⟨h1, h2⟩ := h
  rw [lt_div_iff₀ hta] at h1
  rw [div_lt_iff₀ hta] at h2
  constructor
  · linarith
  · linarith

namespace W1

lemma int_theta_y_of_nonneg (a T t1 : ℝ) (ha : 0 ≤ a) (ht1 : t1 < T) (θ y : ℝ → ℝ)
    (hθ : ∀ t ∈ Ioc 0 t1, t ^ a / 2 ≤ θ t ∧ θ t ≤ 2 * t ^ a)
    (hθc : ContinuousOn θ (Ioo 0 T)) (hyc : ContinuousOn y (Ioo 0 T))
    (hint : IntegrableOn (fun t => θ t * y t ^ 2) (Ioo 0 T)) :
    IntegrableOn (fun t => θ t * y t) (Ioo 0 t1) := by
  have hsub : Ioo 0 t1 ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht1.le
  have hθm : AEStronglyMeasurable θ (volume.restrict (Ioo 0 t1)) :=
    (hθc.mono hsub).aestronglyMeasurable measurableSet_Ioo
  have hθi : IntegrableOn θ (Ioo 0 t1) := by
    refine IntegrableOn.of_bound measure_Ioo_lt_top hθm (2 * t1 ^ a) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => ?_)
    have h := hθ t ⟨ht.1, ht.2.le⟩
    have hpos : 0 < t ^ a := Real.rpow_pos_of_pos ht.1 a
    have hle : t ^ a ≤ t1 ^ a := Real.rpow_le_rpow ht.1.le ht.2.le ha
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [h.1])]
    linarith [h.2]
  have h2 : IntegrableOn (fun t => θ t * y t ^ 2) (Ioo 0 t1) := hint.mono_set hsub
  have hm : AEStronglyMeasurable (fun t => θ t * y t) (volume.restrict (Ioo 0 t1)) :=
    ((hθc.mono hsub).mul (hyc.mono hsub)).aestronglyMeasurable measurableSet_Ioo
  refine Integrable.mono' (hθi.add h2) hm ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => ?_)
  have h := hθ t ⟨ht.1, ht.2.le⟩
  have hpos : 0 < t ^ a := Real.rpow_pos_of_pos ht.1 a
  have hθp : 0 ≤ θ t := by linarith [h.1]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hθp]
  have hy : |y t| ≤ 1 + y t ^ 2 := by
    nlinarith [abs_nonneg (y t), sq_abs (y t), sq_nonneg (|y t| - 1)]
  show θ t * |y t| ≤ θ t + θ t * y t ^ 2
  nlinarith [mul_le_mul_of_nonneg_left hy hθp]

end W1

lemma int_theta_y (a T t1 : ℝ) (ha : 0 ≤ a) (ht1 : t1 < T) (θ y : ℝ → ℝ)
    (hθ : ∀ t ∈ Ioc 0 t1, t ^ a / 2 ≤ θ t ∧ θ t ≤ 2 * t ^ a)
    (hθc : ContinuousOn θ (Ioo 0 T)) (hyc : ContinuousOn y (Ioo 0 T))
    (hint : IntegrableOn (fun t => θ t * y t ^ 2) (Ioo 0 T)) :
    IntegrableOn (fun t => θ t * y t) (Ioo 0 t1) :=
  W1.int_theta_y_of_nonneg a T t1 ha ht1 θ y hθ hθc hyc hint

lemma endpoint (a lam T : ℝ) (ha : 0 < a) (hlam : 0 ≤ lam) (hT : 0 < T) (θ y g : ℝ → ℝ)
    (hθlim : Tendsto (fun t => θ t / t ^ a) (𝓝[>] 0) (𝓝 1))
    (hy : ∀ t ∈ Ioo 0 T, HasDerivAt y (g t) t)
    (hg : ContinuousOn g (Ioo 0 T))
    (hθc : ContinuousOn θ (Ioo 0 T))
    (hF : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => θ s * g s) (-(lam * θ t * y t)) t)
    (hflux : Tendsto (fun t => θ t * g t) (𝓝[>] 0) (𝓝 0))
    (hint : IntegrableOn (fun t => θ t * y t ^ 2) (Ioo 0 T)) :
    (∃ L, Tendsto y (𝓝[>] 0) (𝓝 L)) ∧ Tendsto g (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨t0, ht0, h2t0, hθ2⟩ := choose_t0 a T hT θ hθlim
  have hθ : ∀ t ∈ Ioc 0 t0, t ^ a / 2 ≤ θ t ∧ θ t ≤ 2 * t ^ a := fun t ht =>
    hθ2 t ⟨ht.1, by linarith [ht.2]⟩
  have hyc : ContinuousOn y (Ioo 0 T) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have hint1 : IntegrableOn (fun t => θ t * y t) (Ioo 0 (2 * t0)) :=
    int_theta_y a T (2 * t0) ha.le h2t0 θ y hθ2 hθc hyc hint
  have hy1 : ∀ t ∈ Ioo 0 (2 * t0), HasDerivAt y (g t) t := fun t ht =>
    hy t ⟨ht.1, by linarith [ht.2]⟩
  have hF1 : ∀ t ∈ Ioo 0 (2 * t0), HasDerivAt (fun s => θ s * g s) (-(lam * θ t * y t)) t :=
    fun t ht => hF t ⟨ht.1, by linarith [ht.2]⟩
  have hFeq0 := flux_eq (2 * t0) lam θ y g hF1 hflux hint1
  have hFeq : ∀ t ∈ Ioc 0 t0, θ t * g t = -(lam * ∫ x in (0:ℝ)..t, θ x * y x) :=
    fun t ht => hFeq0 t ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨K, hK⟩ := int_bound t0 (fun t => θ t * y t)
    (hint1.mono_set (fun x hx => ⟨hx.1, by linarith [hx.2]⟩))
  obtain ⟨C, hC, hbdd⟩ := y_bounded a lam t0 (2 * t0) ha hlam ht0 (by linarith) θ y g hθ hy1 hFeq K hK
  have hgs := g_small a lam t0 C hlam hC ha θ y g hθ hFeq hbdd
  refine ⟨?_, ?_⟩
  · exact y_limit t0 (2 * t0) (4 * lam * C * t0) ht0 (by linarith) y g hy1
      (hg.mono (fun x hx => ⟨hx.1, by linarith [hx.2]⟩))
      (fun t ht => (hgs t ht).trans (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ => 4 * lam * C * t) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => 4 * lam * C * t) (𝓝 0) (𝓝 (4 * lam * C * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      simpa using this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall (fun t => norm_nonneg _)) ?_ hlim
    have hmem : Ioo 0 t0 ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT ht0
    filter_upwards [hmem] with t ht
    rw [Real.norm_eq_abs]
    exact hgs t ⟨ht.1, ht.2.le⟩

lemma memLp_to_int (R : ℝ) (θ y : ℝ → ℝ) (hθc : ContinuousOn θ (Ioo 0 R))
    (hθpos : ∀ t ∈ Ioo 0 R, 0 < θ t)
    (hL2 : MemLp y 2 (OMA.S_mo_392003.weightedMeasure R θ)) :
    IntegrableOn (fun t => θ t * y t ^ 2) (Ioo 0 R) := by
  have hm : AEMeasurable (fun t => (θ t).toNNReal)
      (volume.restrict (Ioo 0 R)) :=
    (hθc.aemeasurable measurableSet_Ioo).real_toNNReal
  have hi : IntegrableOn (fun t => ((θ t).toNNReal : ℝ) • y t ^ 2) (Ioo 0 R) :=
    (integrable_withDensity_iff_integrable_coe_smul₀ hm).mp hL2.integrable_sq
  refine hi.congr_fun ?_ measurableSet_Ioo
  intro t ht
  simp only [Real.coe_toNNReal _ (hθpos t ht).le, smul_eq_mul]

lemma reflect_int (R : ℝ) (f : ℝ → ℝ) (hf : IntegrableOn f (Ioo 0 R)) :
    IntegrableOn (fun t => f (R - t)) (Ioo 0 R) := by
  rcases le_or_gt R 0 with hR | hR
  · rw [Ioo_eq_empty (not_lt.mpr hR)]
    exact integrableOn_empty
  · have h1 : IntervalIntegrable f volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (f := f) (μ := volume) hR.le).mpr hf
    have h2 := h1.comp_sub_left R
    simp only [sub_zero, sub_self] at h2
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (f := fun t => f (R - t))
      (μ := volume) hR.le).mp h2.symm

lemma reflect_lim (R : ℝ) (f : ℝ → ℝ) (l : Filter ℝ) (hf : Tendsto f (𝓝[<] R) l) :
    Tendsto (fun t => f (R - t)) (𝓝[>] 0) l := by
  have h : Tendsto (fun t : ℝ => R - t) (𝓝[>] 0) (𝓝[<] R) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun t : ℝ => R - t) (𝓝 0) (𝓝 (R - 0)) := tendsto_const_nhds.sub tendsto_id
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Set.mem_Iio, Set.mem_Ioi] at ht ⊢
      linarith
  exact hf.comp h

lemma reflect_lim' (R : ℝ) (f : ℝ → ℝ) (l : Filter ℝ) (hf : Tendsto f (𝓝[>] 0) l) :
    Tendsto (fun t => f (R - t)) (𝓝[<] R) l := by
  have h : Tendsto (fun t : ℝ => R - t) (𝓝[<] R) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun t : ℝ => R - t) (𝓝 R) (𝓝 (R - R)) := tendsto_const_nhds.sub tendsto_id
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Set.mem_Iio, Set.mem_Ioi] at ht ⊢
      linarith
  exact hf.comp h

lemma ode_facts (R lam : ℝ) (θ y : ℝ → ℝ)
    (hθ : ContDiffOn ℝ ∞ θ (Ioo 0 R)) (hy : ContDiffOn ℝ 2 y (Ioo 0 R))
    (hode : ∀ t ∈ Ioo 0 R, deriv (fun s => θ s * deriv y s) t + lam * θ t * y t = 0) :
    (∀ t ∈ Ioo 0 R, HasDerivAt y (deriv y t) t) ∧ ContinuousOn (deriv y) (Ioo 0 R) ∧
      ContinuousOn θ (Ioo 0 R) ∧
      (∀ t ∈ Ioo 0 R, HasDerivAt (fun s => θ s * deriv y s) (-(lam * θ t * y t)) t) := by
  have hO : IsOpen (Ioo (0:ℝ) R) := isOpen_Ioo
  have hyd : DifferentiableOn ℝ y (Ioo 0 R) := hy.differentiableOn (by simp)
  have hdy : ContDiffOn ℝ 1 (deriv y) (Ioo 0 R) := hy.deriv_of_isOpen hO (by norm_num)
  have hθd : DifferentiableOn ℝ θ (Ioo 0 R) := hθ.differentiableOn (by simp)
  have hdyd : DifferentiableOn ℝ (deriv y) (Ioo 0 R) := hdy.differentiableOn (by simp)
  refine ⟨fun t ht => (hyd.differentiableAt (hO.mem_nhds ht)).hasDerivAt,
    hdy.continuousOn, hθd.continuousOn, fun t ht => ?_⟩
  have hd : DifferentiableAt ℝ (fun s => θ s * deriv y s) t :=
    (hθd.differentiableAt (hO.mem_nhds ht)).mul (hdyd.differentiableAt (hO.mem_nhds ht))
  have he := hode t ht
  have h2 : deriv (fun s => θ s * deriv y s) t = -(lam * θ t * y t) := by linarith
  rw [← h2]
  exact hd.hasDerivAt

lemma extension (R : ℝ) (hR : 0 < R) (y : ℝ → ℝ)
    (hy : ∀ t ∈ Ioo 0 R, HasDerivAt y (deriv y t) t)
    (L0 L1 : ℝ) (h0 : Tendsto y (𝓝[>] 0) (𝓝 L0)) (h1 : Tendsto y (𝓝[<] R) (𝓝 L1))
    (d0 : Tendsto (deriv y) (𝓝[>] 0) (𝓝 0)) (d1 : Tendsto (deriv y) (𝓝[<] R) (𝓝 0)) :
    OMA.S_mo_392003.HasNeumannExtension R y := by
  classical
  let Y : ℝ → ℝ := fun t => if t = 0 then L0 else if t = R then L1 else y t
  have hY0 : Y 0 = L0 := by simp [Y]
  have hY1 : Y R = L1 := by simp [Y, ne_of_gt hR]
  have heq : EqOn Y y (Ioo 0 R) := by
    intro t ht
    simp [Y, ne_of_gt ht.1, ne_of_lt ht.2]
  have hnear : ∀ t ∈ Ioo 0 R, Y =ᶠ[𝓝 t] y := by
    intro t ht
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact heq hu
  have hdiff : ∀ t ∈ Ioo 0 R, HasDerivAt Y (deriv y t) t := by
    intro t ht
    exact (hy t ht).congr_of_eventuallyEq (hnear t ht)
  have hdiffOn : DifferentiableOn ℝ Y (Ioo 0 R) := by
    intro t ht
    exact (hdiff t ht).differentiableAt.differentiableWithinAt
  have heq0 : Y =ᶠ[𝓝[>] 0] y := by
    filter_upwards [Ioo_mem_nhdsGT hR] with t ht
    exact heq ht
  have heq1 : Y =ᶠ[𝓝[<] R] y := by
    filter_upwards [Ioo_mem_nhdsLT hR] with t ht
    exact heq ht
  have hc0 : ContinuousWithinAt Y (Ioo 0 R) 0 := by
    change Tendsto Y (𝓝[Ioo 0 R] 0) (𝓝 (Y 0))
    rw [hY0]
    exact (h0.congr' heq0.symm).mono_left (nhdsWithin_mono 0 Ioo_subset_Ioi_self)
  have hc1 : ContinuousWithinAt Y (Ioo 0 R) R := by
    change Tendsto Y (𝓝[Ioo 0 R] R) (𝓝 (Y R))
    rw [hY1]
    exact (h1.congr' heq1.symm).mono_left (nhdsWithin_mono R Ioo_subset_Iio_self)
  have hd0 : Tendsto (deriv Y) (𝓝[>] 0) (𝓝 0) := by
    apply d0.congr'
    filter_upwards [Ioo_mem_nhdsGT hR] with t ht
    exact (hnear t ht).deriv_eq.symm
  have hd1 : Tendsto (deriv Y) (𝓝[<] R) (𝓝 0) := by
    apply d1.congr'
    filter_upwards [Ioo_mem_nhdsLT hR] with t ht
    exact (hnear t ht).deriv_eq.symm
  have hleft : HasDerivWithinAt Y 0 (Icc 0 R) 0 :=
    (hasDerivWithinAt_Ici_of_tendsto_deriv hdiffOn hc0 (Ioo_mem_nhdsGT hR) hd0).mono
      Icc_subset_Ici_self
  have hright : HasDerivWithinAt Y 0 (Icc 0 R) R :=
    (hasDerivWithinAt_Iic_of_tendsto_deriv hdiffOn hc1 (Ioo_mem_nhdsLT hR) hd1).mono
      Icc_subset_Iic_self
  refine ⟨Y, heq, ?_, hleft, hright⟩
  intro t ht
  by_cases ht0 : t = 0
  · subst t
    exact hleft.continuousWithinAt
  by_cases htR : t = R
  · subst t
    exact hright.continuousWithinAt
  exact (hdiff t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 htR⟩).continuousAt.continuousWithinAt

end OMA.Sol392003

open OMA.Sol392003 in
theorem OMA.solution : type_of% @OMA.S_mo_392003.main := by
  intro R a hR ha θ hθ hθpos hθend lam hlam y hy
  obtain ⟨hy2, hL2, _, hode, hfl0, hflR⟩ := hy
  obtain ⟨hyd, hgc, hθc, hF⟩ := ode_facts R lam θ y hθ hy2 hode
  have hint := memLp_to_int R θ y hθc hθpos hL2
  obtain ⟨⟨L0, hL0⟩, hd0⟩ := endpoint a lam R ha hlam hR θ y (deriv y) hθend.1 hyd hgc hθc hF
    hfl0 hint
  have hθend' : Tendsto (fun t => θ (R - t) / t ^ a) (𝓝[>] 0) (𝓝 1) := by
    have := reflect_lim R (fun t => θ t / (R - t) ^ a) _ hθend.2
    simpa using this
  have hyd' : ∀ t ∈ Ioo 0 R, HasDerivAt (fun s => y (R - s)) (-deriv y (R - t)) t := by
    intro t ht
    have hm : R - t ∈ Ioo 0 R := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hm' : R - t ∈ Ioo 0 R := hm
    exact HasDerivAt.comp_const_sub R t (hyd (R - t) hm')
  have hgc' : ContinuousOn (fun t => -deriv y (R - t)) (Ioo 0 R) := by
    refine (hgc.comp (continuousOn_const.sub continuousOn_id) ?_).neg
    intro t ht
    exact ⟨by simp; linarith [ht.2], by simp; linarith [ht.1]⟩
  have hθc' : ContinuousOn (fun t => θ (R - t)) (Ioo 0 R) := by
    refine hθc.comp (continuousOn_const.sub continuousOn_id) ?_
    intro t ht
    exact ⟨by simp; linarith [ht.2], by simp; linarith [ht.1]⟩
  have hF' : ∀ t ∈ Ioo 0 R, HasDerivAt (fun s => θ (R - s) * -deriv y (R - s))
      (-(lam * θ (R - t) * y (R - t))) t := by
    intro t ht
    have hm : R - t ∈ Ioo 0 R := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h0 := HasDerivAt.comp_const_sub R t (hF (R - t) hm)
    have h1 := h0.const_mul (-1)
    have heq : (fun s => θ (R - s) * -deriv y (R - s)) =
        fun s => -1 * (θ (R - s) * deriv y (R - s)) := by
      funext s; ring
    rw [heq]; exact h1.congr_deriv (by ring)
  have hfl' : Tendsto (fun t => θ (R - t) * -deriv y (R - t)) (𝓝[>] 0) (𝓝 0) := by
    have := (reflect_lim R (fun t => θ t * deriv y t) _ hflR).neg
    simpa using this
  have hint' := reflect_int R (fun t => θ t * y t ^ 2) hint
  obtain ⟨⟨L1, hL1⟩, hd1⟩ := endpoint a lam R ha hlam hR (fun t => θ (R - t))
    (fun t => y (R - t)) (fun t => -deriv y (R - t)) hθend' hyd' hgc' hθc' hF' hfl' hint'
  have hL1' : Tendsto y (𝓝[<] R) (𝓝 L1) := by
    have := reflect_lim' R (fun t => y (R - t)) _ hL1
    simpa using this
  have hd1' : Tendsto (deriv y) (𝓝[<] R) (𝓝 0) := by
    have := (reflect_lim' R (fun t => -deriv y (R - t)) _ hd1).neg
    simpa using this
  exact extension R hR y hyd L0 L1 hL0 hL1' hd0 hd1'
