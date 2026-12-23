import OMAStatements.S_mo_330618
open OMA.S_mo_330618
open Real MeasureTheory Set Filter BesselQuad
open scoped Topology
noncomputable section

lemma osc (x d b c : ℝ) (hx : 0 < x) (hd : 0 < d) (hdb : d ≤ b) (hle : b ≤ π / 2) :
    |∫ t in d..b, Real.cos (x * Real.cos t - c)| ≤ 2 / (x * Real.sin d) := by
  let u : ℝ → ℝ := fun t => (x * sin t)⁻¹
  let du : ℝ → ℝ := fun t => -(x * cos t) / (x * sin t)^2
  let v : ℝ → ℝ := fun t => -sin (x * cos t - c)
  let dv : ℝ → ℝ := fun t => -(cos (x * cos t - c) * (x * -sin t))
  have hp (t : ℝ) (ht : t ∈ uIcc d b) : 0 < x * sin t := by
    rw [uIcc_of_le hdb] at ht
    exact mul_pos hx (sin_pos_of_pos_of_lt_pi (hd.trans_le ht.1)
      (ht.2.trans_lt (by linarith [Real.pi_pos])))
  have hu (t : ℝ) (ht : t ∈ uIcc d b) : HasDerivAt u (du t) t :=
    ((Real.hasDerivAt_sin t).const_mul x).inv (hp t ht).ne'
  have hv (t : ℝ) (_ : t ∈ uIcc d b) : HasDerivAt v (dv t) t :=
    (((Real.hasDerivAt_cos t).const_mul x).sub_const c).sin.neg
  have hc : ContinuousOn du (uIcc d b) := by
    unfold du
    exact ContinuousOn.div₀ (by fun_prop) (by fun_prop) (fun t ht => pow_ne_zero _ (hp t ht).ne')
  have hi : IntervalIntegrable du volume d b := hc.intervalIntegrable
  have hj : IntervalIntegrable dv volume d b :=
    (show Continuous dv by unfold dv; fun_prop).intervalIntegrable _ _
  have he : (∫ t in d..b, cos (x * cos t - c)) =
      ∫ t in d..b, u t * dv t := by
    apply intervalIntegral.integral_congr
    intro t ht
    change cos (x * cos t - c) = (x * sin t)⁻¹ * -(cos (x * cos t - c) * (x * -sin t))
    rw [mul_neg x (sin t), mul_neg (cos (x * cos t - c)), neg_neg, mul_comm (cos (x * cos t - c)), inv_mul_cancel_left₀ (hp t ht).ne']
  have hb : |∫ t in d..b, du t * v t| ≤ u d - u b := by
    calc
      _ ≤ ∫ t in d..b, |du t * v t| := intervalIntegral.abs_integral_le_integral_abs hdb
      _ ≤ ∫ t in d..b, -du t := by
        have hv' : ContinuousOn v (uIcc d b) := by unfold v; fun_prop
        refine intervalIntegral.integral_mono_on hdb (hc.mul hv').abs.intervalIntegrable hi.neg ?_
        intro t ht
        have hcos := Real.cos_nonneg_of_mem_Icc (x := t) ⟨by linarith [ht.1], ht.2.trans hle⟩
        have hdu : du t ≤ 0 := div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (mul_nonneg hx.le hcos)) (sq_nonneg _)
        rw [abs_mul, abs_of_nonpos hdu]
        exact mul_le_of_le_one_right (neg_nonneg.mpr hdu)
          (by simpa only [v, abs_neg] using Real.abs_sin_le_one (x * cos t - c))
      _ = _ := by rw [intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hu hi, neg_sub]
  have hud : 0 ≤ u d := (inv_pos.mpr (hp d left_mem_uIcc)).le
  have hub : 0 ≤ u b := (inv_pos.mpr (hp _ right_mem_uIcc)).le
  have hbd : |u d * v d| ≤ u d := by
    rw [abs_mul, abs_of_nonneg hud]
    exact mul_le_of_le_one_right hud (by simpa only [v, abs_neg] using Real.abs_sin_le_one (x * cos d - c))
  have hbb : |u b * v b| ≤ u b := by
    rw [abs_mul, abs_of_nonneg hub]
    exact mul_le_of_le_one_right hub (by simpa only [v, abs_neg] using Real.abs_sin_le_one (x * cos b - c))
  rw [he, intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hi hj, div_eq_mul_inv]
  change _ ≤ 2 * u d
  rw [abs_le] at hb hbd hbb ⊢
  constructor <;> linarith only [hb.1, hb.2, hbd.1, hbd.2, hbb.1, hbb.2]


lemma quad_bound (f g : ℝ → ℝ) (a b c : ℝ) (n : ℕ) (hn : 0 < n) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x-y| ≤ (b-a)/(n:ℝ) → |g x - f y| ≤ c) :
    |quad g a b n - (∫ x in a..b, f x)| ≤ c * (b-a) := by
  let d := (b - a) / (n : ℝ)
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg n)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnd : (n : ℝ) * d = b - a := by unfold d; field_simp
  let p : ℕ → ℝ := fun i => a + (i : ℝ) * d
  have p0 : p 0 = a := by simp [p]
  have pn : p n = b := by change a + (n : ℝ) * d = b; rw [hnd]; ring
  have pm : Monotone p := fun _ _ hij =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hd)
  have pstep (i : ℕ) : p (i + 1) - p i = d := by simp only [p, Nat.cast_add, Nat.cast_one]; ring
  have sub (i : ℕ) (hi : i < n) : Icc (p i) (p (i + 1)) ⊆ Icc a b :=
    Icc_subset_Icc (p0 ▸ pm (Nat.zero_le i)) (pn ▸ pm (show i + 1 ≤ n from hi))
  have hint (i : ℕ) (hi : i < n) : IntervalIntegrable f volume (p i) (p (i + 1)) :=
    (hf.mono (sub i hi)).intervalIntegrable_of_Icc (pm (Nat.le_succ i))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := n) hint
  rw [p0, pn] at hsum
  change |(∑ i ∈ Finset.range n, d * g (p i)) - (∫ x in a..b, f x)| ≤ c * (b-a)
  rw [← Real.norm_eq_abs, ← hsum, ← Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => c * d) ?_) ?_
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    have hle := pm (Nat.le_succ i)
    have constEq : d * g (p i) = ∫ _ in p i..p (i + 1), g (p i) := by
      rw [intervalIntegral.integral_const, pstep, smul_eq_mul]
    rw [constEq, ← intervalIntegral.integral_sub intervalIntegrable_const (hint i hi')]
    have hbound : ∀ x ∈ Set.uIoc (p i) (p (i + 1)), ‖g (p i) - f x‖ ≤ c := by
      intro x hx
      rw [Set.uIoc_of_le hle] at hx
      rw [Real.norm_eq_abs]
      apply hc _ (sub i hi' (left_mem_Icc.mpr hle)) _ (sub i hi' (Ioc_subset_Icc_self hx))
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
      change x - p i ≤ d
      rw [← pstep i]
      exact sub_le_sub hx.2 le_rfl
    simpa only [pstep, abs_of_nonneg hd] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x => g (p i) - f x) hbound)
  · apply le_of_eq
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm, hnd]

lemma quad_lim (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (quad f a b) atTop (𝓝 (∫ x in a..b, f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < b - a + 1 := by linarith
  let c := ε / (b - a + 1)
  have hc : 0 < c := div_pos hε hp
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) c hc
  have ht : Tendsto (fun n : ℕ => (b - a) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually (gt_mem_nhds hδ)] with n hn hsmall
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (quad_bound f f a b c n hn hab hf ?_) ?_
  · intro x hx y hy hxy
    rw [← Real.dist_eq] at hxy ⊢
    exact (hcont x hx y hy (lt_of_le_of_lt hxy hsmall)).le
  · calc
      c * (b - a) < c * (b - a + 1) := mul_lt_mul_of_pos_left (by linarith) hc
      _ = ε := div_mul_cancel₀ _ hp.ne'

lemma cut_bound (f : ℝ → ℝ) (hf : ContinuousOn f (Ioi 0)) (A B : ℝ)
    (h0 : ∀ x : ℝ, 0 < x → x ≤ 1 → |f x| ≤ A * x ^ (-(1/2 : ℝ)))
    (h1 : ∀ x : ℝ, 1 ≤ x → |f x| ≤ B * x ^ (-(3/2 : ℝ))) :
    IntegrableOn f (Ioi 0) ∧ ∀ R : ℝ, 1 ≤ R →
      |(∫ x in Ioi (0:ℝ), f x) - (∫ x in (1/R)..R, f x)| ≤ 2 * (A+B) / Real.sqrt R := by
  have control (s : Set ℝ) (hs : MeasurableSet s) (hs' : s ⊆ Ioi 0)
      (g : ℝ → ℝ) (hg : IntegrableOn g s) (hb : ∀ x ∈ s, |f x| ≤ g x) :
      IntegrableOn f s ∧ |∫ x in s, f x| ≤ ∫ x in s, g x := by
    have h : ∀ᵐ x ∂volume.restrict s, ‖f x‖ ≤ g x := by
      filter_upwards [ae_restrict_mem hs] with x hx
      rw [Real.norm_eq_abs]
      exact hb x hx
    exact ⟨hg.mono' ((hf.mono hs').aestronglyMeasurable hs) h,
      by simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_of_norm_le hg h⟩
  have small (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
      IntegrableOn f (Ioc 0 r) ∧ |∫ x in (0:ℝ)..r, f x| ≤ 2 * A * Real.sqrt r := by
    have he : (-1 : ℝ) < -(1/2 : ℝ) := by norm_num
    have hg : IntegrableOn (fun x : ℝ => x ^ (-(1/2 : ℝ))) (Ioc 0 r) :=
      (intervalIntegral.intervalIntegrable_rpow' he).1
    rw [intervalIntegral.integral_of_le hr]
    obtain ⟨hi, h⟩ := control _ measurableSet_Ioc Ioc_subset_Ioi_self _ (hg.const_mul A)
      (fun x hx => h0 x hx.1 (hx.2.trans hr'))
    refine ⟨hi, h.trans_eq ?_⟩
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hr,
      integral_rpow (Or.inl he), show -(1/2 : ℝ) + 1 = 1/2 by norm_num,
      Real.zero_rpow (by norm_num : (1/2 : ℝ) ≠ 0), ← Real.sqrt_eq_rpow]
    ring
  have large (r : ℝ) (hr : 1 ≤ r) :
      IntegrableOn f (Ioi r) ∧ |∫ x in Ioi r, f x| ≤ 2 * B / Real.sqrt r := by
    have hp : 0 < r := lt_of_lt_of_le zero_lt_one hr
    have he : -(3/2 : ℝ) < -1 := by norm_num
    have hg := integrableOn_Ioi_rpow_of_lt he hp
    obtain ⟨hi, h⟩ := control _ measurableSet_Ioi (Ioi_subset_Ioi hp.le) _ (hg.const_mul B)
      (fun x hx => h1 x (hr.trans (mem_Ioi.mp hx).le))
    refine ⟨hi, h.trans_eq ?_⟩
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt he hp,
      show -(3/2 : ℝ) + 1 = -(1/2 : ℝ) by norm_num, Real.rpow_neg hp.le,
      ← Real.sqrt_eq_rpow]
    ring
  have hi : IntegrableOn f (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
    exact (small 1 zero_le_one le_rfl).1.union (large 1 le_rfl).1
  refine ⟨hi, ?_⟩
  intro R hR
  have hp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hq : 0 ≤ 1/R := by positivity
  have hq' := hi.mono_set (Ioi_subset_Ioi hq)
  have hleft := (small (1/R) hq ((div_le_iff₀ hp).mpr (by simpa using hR))).2
  have hright := large R hR
  rw [← intervalIntegral.integral_interval_add_Ioi hi hq',
    ← intervalIntegral.integral_interval_add_Ioi hq' hright.1,
    show ∀ a b c : ℝ, a + (b + c) - b = a + c by intros; ring]
  refine (abs_add_le _ _).trans ((add_le_add hleft hright.2).trans_eq ?_)
  rw [one_div, Real.sqrt_inv]
  ring


lemma Jcont (k : ℤ) : Continuous (J k) := by
  unfold J kernel
  fun_prop

lemma Junit (k : ℤ) (x : ℝ) : |J k x| ≤ 1 := by
  have h : |∫ t in (0:ℝ)..π/2, kernel k x t| ≤ π/2 := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_).trans ?_
    · intro t _
      rw [Real.norm_eq_abs, kernel, abs_mul]
      exact mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (abs_cos_le_one _)
    · rw [sub_zero, abs_of_pos (by positivity), one_mul]
  rw [J, abs_mul, abs_of_pos (show 0 < 2 / π by positivity)]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 / π)).trans
    (by field_simp; exact le_rfl)

lemma primitive_bound (x c b : ℝ) (hx : 1 ≤ x) (hb : b ∈ Icc (0:ℝ) (π/2)) :
    |∫ t in (0:ℝ)..b, cos (x * cos t - c)| ≤ 5 / sqrt x := by
  have xp : 0 < x := by linarith
  let d := 1 / sqrt x
  have dp : 0 < d := by unfold d; positivity
  have small (a : ℝ) (ha : 0 ≤ a) :
      |∫ t in (0:ℝ)..a, cos (x * cos t - c)| ≤ a := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_).trans ?_
    · intro t _
      rw [Real.norm_eq_abs]
      exact abs_cos_le_one _
    · rw [sub_zero, abs_of_nonneg ha, one_mul]
  rcases le_total b d with h|h
  · exact (small b hb.1).trans (h.trans (div_le_div_of_nonneg_right (by norm_num) (sqrt_nonneg _)))
  have hs : sqrt x / 2 ≤ x * sin d := by
    calc
      _ = x * (1 / 2 * d) := by
        unfold d
        field_simp
        nlinarith [sq_sqrt xp.le]
      _ ≤ x * sin d := by
        apply mul_le_mul_of_nonneg_left _ xp.le
        exact (mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ 2/π by
          rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four]) dp.le).trans
            (mul_le_sin dp.le (h.trans hb.2))
  have hc : Continuous fun t => cos (x * cos t - c) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 d) (hc.intervalIntegrable d b)]
  refine (abs_add_le _ _).trans ((add_le_add (small d dp.le) (osc x d b c xp dp h hb.2)).trans ?_)
  calc
    _ ≤ d + 2 / (sqrt x / 2) := by gcongr
    _ = _ := by unfold d; ring

lemma Jdecay (k : ℤ) (x : ℝ) (hx : 1 ≤ x) :
    |J k x| ≤ 5 * (1 + |(k : ℝ)|) / sqrt x := by
  let c := (k : ℝ) * (π / 2)
  let f := fun t : ℝ => cos (x * cos t - c)
  let F := fun b : ℝ => ∫ t in (0:ℝ)..b, f t
  let u := fun t : ℝ => cos ((k : ℝ) * t)
  let v := fun t : ℝ => -sin ((k : ℝ) * t) * (k : ℝ)
  have cf : Continuous f := by unfold f; fun_prop
  have df (t : ℝ) : HasDerivAt F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable _ _)
      cf.stronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  have du (t : ℝ) : HasDerivAt u (v t) t := by
    simpa [u, v] using ((hasDerivAt_id' t).const_mul (k : ℝ)).cos
  have cv : Continuous v := by unfold v; fun_prop
  have hp : 0 < π / 2 := by positivity
  have xp : 0 < x := by linarith
  have hF : F 0 = 0 := by simp [F]
  have hi : |∫ t in (0:ℝ)..π/2, v t * F t| ≤
      (|(k : ℝ)| * (5 / sqrt x)) * (π/2) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := |(k : ℝ)| * (5 / sqrt x)) ?_).trans ?_
    · intro t ht
      rw [uIoc_of_le hp.le] at ht
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ?_ (primitive_bound x c t hx ⟨ht.1.le, ht.2⟩) (abs_nonneg _) (abs_nonneg _)
      unfold v
      rw [abs_mul, abs_neg]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)
    · rw [sub_zero, abs_of_pos hp]
  have he : |u (π/2) * F (π/2)| ≤ 5 / sqrt x := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans
      (primitive_bound x c _ hx ⟨hp.le, le_rfl⟩)
  change |2 / π * ∫ t in (0:ℝ)..π/2, u t * f t| ≤ _
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ => du t) (fun t _ => df t) (cv.intervalIntegrable _ _) (cf.intervalIntegrable _ _),
    hF, mul_zero, sub_zero, abs_mul, abs_of_pos (by positivity : 0 < 2 / π)]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add he hi))
    (by positivity : 0 ≤ 2 / π)).trans ?_
  field_simp
  nlinarith [pi_gt_three]

lemma mul_error (a b c d : ℝ) (ha : |a| ≤ 1) (hd : |d| ≤ 1) :
    |a*b-c*d| ≤ |a-c| + |b-d| := by
  rw [show a*b-c*d = (a-c)*d+a*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hd)
    (mul_le_of_le_one_left (abs_nonneg _) ha)

lemma sample_unit (k : ℤ) (x : ℝ) (m : ℕ) (hm : 0 < m) :
    |sampleJ m k x| ≤ 1 := by
  have h := quad_bound (fun _ => 0) (kernel k x) 0 (π/2) 1 m hm
    (by positivity) continuousOn_const (by
      intro t _ u _ _
      rw [sub_zero, kernel, abs_mul]
      exact mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (abs_cos_le_one _))
  simp only [intervalIntegral.integral_zero, sub_zero, one_mul] at h
  rw [sampleJ, abs_mul, abs_of_pos (show 0 < 2 / π by positivity)]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 / π)).trans
    (by field_simp; exact le_rfl)

lemma inner_error (k : ℤ) (x y R d : ℝ) (m : ℕ) (hm : 0 < m)
    (hx : |x| ≤ R) (hd : |x-y| ≤ d) :
    |sampleJ m k x - J k y| ≤ d + (|(k:ℝ)| + R) * ((π/2)/(m:ℝ)) := by
  let e := (π/2)/(m:ℝ)
  have h := quad_bound (kernel k y) (kernel k x) 0 (π/2) (d + (|(k:ℝ)| + R)*e)
    m hm (by positivity) (by unfold kernel; fun_prop) (by
      intro t _ u _ htu
      rw [sub_zero] at htu
      unfold kernel
      refine (mul_error _ _ _ _ (abs_cos_le_one _) (abs_cos_le_one _)).trans ?_
      have h1 : |cos (k*t) - cos (k*u)| ≤ |(k:ℝ)| * e := by
        refine (abs_cos_sub_cos_le _ _).trans ?_
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left htu (abs_nonneg _)
      refine (add_le_add h1 (abs_cos_sub_cos_le _ _)).trans ?_
      rw [sub_sub_sub_cancel_right, show x*cos t-y*cos u =
        x*(cos t-cos u)+(x-y)*cos u by ring]
      have h2 := mul_le_mul hx ((abs_cos_sub_cos_le t u).trans htu)
        (abs_nonneg _) ((abs_nonneg _).trans hx)
      have h3 := (mul_le_of_le_one_right (abs_nonneg (x-y)) (abs_cos_le_one u)).trans hd
      refine (add_le_add le_rfl (abs_add_le _ _)).trans ?_
      rw [abs_mul, abs_mul]
      unfold e at *
      linarith)
  rw [sub_zero] at h
  rw [sampleJ, J, ← mul_sub, abs_mul, abs_of_pos (show 0 < 2 / π by positivity)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 / π)).trans_eq ?_
  unfold e
  field_simp

lemma product_error {N : ℕ} (s : Finset (Fin N)) (a b : Fin N → ℝ)
    (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) :
    |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact (mul_error _ _ _ _ (ha i) (by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => hb j))).trans
        (add_le_add le_rfl ih)

lemma logLocal (R : ℝ) (hR : 1 ≤ R) :
    (∀ x ∈ Icc (1/R) R, |Real.log x| ≤ R) ∧
    (∀ x ∈ Icc (1/R) R, ∀ y ∈ Icc (1/R) R,
      |Real.log x - Real.log y| ≤ R * |x-y|) := by
  have hp : 0 < R := by linarith
  have pos (x : ℝ) (hx : x ∈ Icc (1/R) R) : 0 < x :=
    lt_of_lt_of_le (one_div_pos.mpr hp) hx.1
  have invBound (x : ℝ) (hx : x ∈ Icc (1/R) R) : x⁻¹ ≤ R := by
    rw [← one_div, div_le_iff₀ (pos x hx), mul_comm]
    exact (div_le_iff₀ hp).mp hx.1
  have upper (x : ℝ) (hx : x ∈ Icc (1/R) R) (y : ℝ) (hy : y ∈ Icc (1/R) R) :
      Real.log x - Real.log y ≤ R * |x-y| := by
    rw [← Real.log_div (pos x hx).ne' (pos y hy).ne']
    calc
      _ ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos (pos x hx) (pos y hy))
      _ = y⁻¹ * (x-y) := by have h := pos y hy; field_simp
      _ ≤ y⁻¹ * |x-y| := mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr (pos y hy).le)
      _ ≤ R * |x-y| := mul_le_mul_of_nonneg_right (invBound y hy) (abs_nonneg _)
  constructor
  · intro x hx
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (pos x hx))
    rw [Real.log_inv] at h
    exact abs_le.mpr ⟨by linarith [invBound x hx],
      by linarith [Real.log_le_sub_one_of_pos (pos x hx), hx.2]⟩
  · intro x hx y hy
    have h := upper y hy x hx
    rw [abs_sub_comm y x] at h
    exact abs_le.mpr ⟨by linarith, upper x hx y hy⟩

lemma prodCont {N : ℕ} (k : Fin N → ℤ) {w : ℝ → ℝ} (hw : ContinuousOn w (Ioi 0)) :
    ContinuousOn (integrand k w) (Ioi 0) :=
  (continuous_finsetProd _ fun i _ => Jcont (k i)).continuousOn.mul hw

lemma finite_lim {N : ℕ} (k : Fin N → ℤ) (w : ℝ → ℝ) (R : ℝ) (n : ℕ) :
    Tendsto (approx k w R n) atTop (𝓝 (quad (integrand k w) (1/R) R n)) := by
  have h (i : Fin N) (x : ℝ) :
      Tendsto (fun m => sampleJ m (k i) x) atTop (𝓝 (J (k i) x)) :=
    (quad_lim (kernel (k i) x) 0 (π / 2) (by positivity)
      (by unfold kernel; fun_prop)).const_mul _
  unfold approx quad integrand
  refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ (Tendsto.mul ?_ tendsto_const_nhds)
  exact tendsto_finsetProd _ fun j _ => h j _

lemma compact_lim {N : ℕ} (k : Fin N → ℤ) {w : ℝ → ℝ} (hw : ContinuousOn w (Ioi 0))
    (R : ℝ) (hR : 1 ≤ R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ m in atTop,
      |(∫ x in (1/R)..R, integrand k w x) - approx k w R n m| < ε := by
  have hp : 0 < R := by linarith
  have hq : 1 / R ≤ R := (div_le_iff₀ hp).mpr (by nlinarith)
  have h := quad_lim (integrand k w) (1/R) R hq
    ((prodCont k hw).mono fun x hx => lt_of_lt_of_le (by positivity : 0 < 1/R) hx.1)
  filter_upwards [Metric.tendsto_nhds.mp h (ε/2) (half_pos hε)] with n hn
  filter_upwards [Metric.tendsto_nhds.mp (finite_lim k w R n) (ε/2) (half_pos hε)] with m hm
  rw [← Real.dist_eq, dist_comm]
  exact lt_of_le_of_lt (dist_triangle _ (quad (integrand k w) (1/R) R n) _)
    (by linarith)

lemma logSlow : Slow Real.log 2 := by
  refine ⟨continuousOn_id.log (fun x hx => ne_of_gt hx), by norm_num, ?_, ?_⟩
  · intro x hx h
    rw [abs_of_nonpos (log_nonpos hx.le h), ← log_inv, rpow_neg hx.le]
    have hl := log_le_rpow_div (inv_nonneg.mpr hx.le) (by norm_num : (0:ℝ) < 1/2)
    rw [Real.inv_rpow hx.le] at hl
    linarith
  · intro x hx
    rw [abs_of_nonneg (log_nonneg hx), sqrt_eq_rpow]
    linarith [log_le_rpow_div (zero_le_one.trans hx) (by norm_num : (0:ℝ) < 1/2)]

lemma certified_rule {N : ℕ} (hn : 4 ≤ N) (k : Fin N → ℤ) {w : ℝ → ℝ} {C : ℝ}
    (hw : Slow w C) : Certified k w C := by
  obtain ⟨hc, hC, small, large⟩ := hw
  have lo (x : ℝ) (hx : 0 < x) (h : x ≤ 1) :
      |integrand k w x| ≤ C * x ^ (-(1/2 : ℝ)) := by
    rw [integrand, abs_mul, Finset.abs_prod]
    apply le_trans _ (small x hx h)
    exact mul_le_of_le_one_left (abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _)
      (fun i _ => Junit (k i) x))
  have hi (x : ℝ) (hx : 1 ≤ x) :
      |integrand k w x| ≤ coeff k * C * x ^ (-(3/2 : ℝ)) := by
    have xp : 0 < x := by linarith
    have cp : 0 ≤ coeff k := Finset.prod_nonneg fun _ _ => by positivity
    have bound : |∏ i, J (k i) x| ≤ coeff k / sqrt x ^ 4 := by
      rw [Finset.abs_prod]
      refine (Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => Jdecay (k i) x hx)).trans ?_
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact div_le_div_of_nonneg_left cp (by positivity)
        (pow_le_pow_right₀ (Real.one_le_sqrt.mpr hx) hn)
    rw [integrand, abs_mul]
    refine (mul_le_mul bound (large x hx) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [rpow_neg xp.le, show (3/2:ℝ) = (1/2:ℝ) * (3:ℕ) by norm_num,
      Real.rpow_mul_natCast xp.le, ← sqrt_eq_rpow]
    field_simp
  obtain ⟨hi', ht⟩ := cut_bound _ (prodCont k hc) C (coeff k * C) lo hi
  refine ⟨hi', ?_, ?_⟩
  · intro R hR W D hW hD bw dw n m hn0 hm
    have hp : 0 < R := by linarith
    have hq : 1 / R ≤ R := (div_le_iff₀ hp).mpr (by nlinarith)
    dsimp only
    refine (abs_sub_le _ (∫ x in (1/R)..R, integrand k w x) _).trans
      (add_le_add (ht R hR) ?_)
    rw [abs_sub_comm, approx]
    refine quad_bound _ _ _ _ _ n hn0 hq
      ((prodCont k hc).mono fun x hx => lt_of_lt_of_le (by positivity : 0 < 1/R) hx.1) ?_
    intro x hx y hy hxy
    let a := fun i => sampleJ m (k i) x
    let b := fun i => J (k i) y
    let A := ∏ i, a i
    let B := ∏ i, b i
    have hB : |B| ≤ 1 := by
      rw [show B = ∏ i, b i from rfl, Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => Junit _ _)
    have ax : |x| ≤ R := by
      rw [abs_of_pos (lt_of_lt_of_le (by positivity : 0 < 1/R) hx.1)]
      exact hx.2
    change |A*w x-B*w y| ≤ _
    rw [show A*w x-B*w y = w x*(A-B)+B*(w x-w y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine add_le_add (mul_le_mul (bw x hx) ?_ (abs_nonneg _) hW)
      ((mul_le_of_le_one_left (abs_nonneg _) hB).trans
        ((dw x hx y hy).trans (mul_le_mul_of_nonneg_left hxy hD)))
    exact (product_error Finset.univ a b (fun i => sample_unit _ _ _ hm)
      (fun i => Junit _ _)).trans (Finset.sum_le_sum fun i _ =>
        inner_error (k i) x y R _ m hm ax hxy)
  intro R hR ε he
  filter_upwards [compact_lim k hc R hR ε he] with n hn'
  filter_upwards [hn'] with m hm
  exact (abs_sub_le _ (∫ x in (1/R)..R, integrand k w x) _).trans_lt
    (add_lt_add_of_le_of_lt (ht R hR) hm)

theorem OMA.solution : type_of% @OMA.S_mo_330618.main := by
  have cert := certified_rule (N := 4) le_rfl (fun _ => 0) logSlow
  refine ⟨?_, cert, fun N _ h k w C hw => certified_rule h k hw, ?_⟩
  · intro R hR
    have hr := zero_le_one.trans hR
    exact cert.2.1 R hR R R hr hr (logLocal R hR).1 (logLocal R hR).2
  intro N _ k w L hw hL ε he
  filter_upwards [eventually_ge_atTop (1:ℝ), Metric.tendsto_nhds.mp hL (ε/2) (half_pos he)]
    with R hR hl
  filter_upwards [compact_lim k hw R hR (ε/2) (half_pos he)] with n hn
  filter_upwards [hn] with m hm
  rw [dist_comm, Real.dist_eq] at hl
  exact (abs_sub_le _ (∫ x in (1/R)..R, integrand k w x) _).trans_lt
    ((add_lt_add hl hm).trans_eq (add_halves ε))
