import OMAStatements.S_mo_262592

open OMA.S_mo_262592 (k a q slope orbit decay regularHeun)
open MeasureTheory Topology Set Filter Real

private lemma kp : (0 : ℝ) < k := by unfold k; norm_num
private lemma ap : (0 : ℝ) < a := by unfold a; norm_num
private lemma akp {z : ℝ} (hz : 0 ≤ z) : 0 < 1 + k * z := by linarith [mul_nonneg kp.le hz]

private lemma orb_pos {x : ℝ} (hx : x ≠ 0) : 0 < orbit x := by
  unfold orbit
  have := rpow_pos_of_pos (abs_pos.mpr hx) (12 / 19 : ℝ)
  have := rpow_pos_of_pos (akp (sq_nonneg x)) (-2673170 / 3616327 : ℝ)
  have := exp_pos (1776 / 1573 * x ^ 2)
  positivity

private lemma orb_hd {x : ℝ} (hx : x ≠ 0) : HasDerivAt orbit (slope x (orbit x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => |t| ^ (12 / 19 : ℝ)) ((12 / 19 : ℝ) * |x| ^ (12 / 19 : ℝ) / x) x := by
    rcases lt_or_gt_of_ne hx with h | h
    · have hp : 0 < -x := neg_pos.mpr h
      refine (((hasDerivAt_rpow_const (p := (12 / 19 : ℝ)) (Or.inl hp.ne')).comp x (hasDerivAt_neg x)).congr_of_eventuallyEq
        (Filter.Eventually.mono (Iio_mem_nhds h) fun t ht => by simp [abs_of_neg ht])).congr_deriv ?_
      rw [rpow_sub hp, rpow_one, abs_of_neg h]; field_simp
    · refine ((hasDerivAt_rpow_const (p := (12 / 19 : ℝ)) (Or.inl h.ne')).congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioi_mem_nhds h) fun t ht => by simp [abs_of_pos ht])).congr_deriv ?_
      rw [rpow_sub h, rpow_one, abs_of_pos h]; field_simp
  have hb := akp (sq_nonneg x)
  have hi2 : HasDerivAt (fun t : ℝ => 1 + k * t ^ 2) (k * (2 * x)) x := by
    simpa using ((hasDerivAt_pow 2 x).const_mul k).const_add 1
  have h2 : HasDerivAt (fun t : ℝ => (1 + k * t ^ 2) ^ (-2673170 / 3616327 : ℝ))
      ((-2673170 / 3616327 : ℝ) * (1 + k * x ^ 2) ^ (-2673170 / 3616327 - 1 : ℝ) * (k * (2 * x))) x := by
    simpa only [Function.comp_def] using
      (hasDerivAt_rpow_const (x := 1 + k * x ^ 2) (p := -2673170 / 3616327) (Or.inl hb.ne')).comp x hi2
  have h3 : HasDerivAt (fun t : ℝ => exp (1776 / 1573 * t ^ 2))
      (exp (1776 / 1573 * x ^ 2) * (1776 / 1573 * (2 * x))) x :=
    (hasDerivAt_exp _).comp x (by simpa using (hasDerivAt_pow 2 x).const_mul (1776 / 1573 : ℝ))
  refine ((h1.mul h2).mul h3).congr_deriv ?_
  rw [rpow_sub hb, rpow_one]; dsimp only [Pi.mul_apply]; unfold orbit OMA.S_mo_262592.slope k
  have : 1 + x ^ 2 * (121 / 304 : ℝ) ≠ 0 := by positivity
  field_simp; ring

private noncomputable def F (z : ℝ) : ℝ := (1 + k * z) ^ q * (1 - z) ^ (-3 / 2 : ℝ)
private noncomputable def g (u : ℝ) : ℝ := u ^ (29 / 19 : ℝ) * (1 + k * u ^ 2) ^ q / (1 - u ^ 2) ^ (3 / 2 : ℝ)
private noncomputable def w (z : ℝ) : ℝ := if z ≤ 0 then 1 else 2 * a * z ^ (-a) * decay (sqrt z)

private lemma F_pos {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) : 0 < F z :=
  mul_pos (rpow_pos_of_pos (akp h0) _) (rpow_pos_of_pos (sub_pos.mpr h1) _)

private lemma F_hd {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) :
    HasDerivAt F (F z * (q / (z + 1 / k) - (3 / 2 : ℝ) / (z - 1))) z := by
  have hA := akp h0; have hB := sub_pos.mpr h1
  have dA0 : HasDerivAt (fun t : ℝ => 1 + k * t) k z := by
    simpa using ((hasDerivAt_id z).const_mul k).const_add 1
  have dA : HasDerivAt (fun t : ℝ => (1 + k * t) ^ q) (q * (1 + k * z) ^ (q - 1) * k) z := by
    simpa only [Function.comp_def] using (hasDerivAt_rpow_const (x := 1 + k * z) (p := q)
      (Or.inl hA.ne')).comp z dA0
  have dB : HasDerivAt (fun t : ℝ => (1 - t) ^ (-3 / 2 : ℝ))
      ((-3 / 2 : ℝ) * (1 - z) ^ (-3 / 2 - 1 : ℝ) * (-1)) z := by
    simpa only [Function.comp_def] using (hasDerivAt_rpow_const (x := 1 - z) (p := -3 / 2)
      (Or.inl hB.ne')).comp z (((hasDerivAt_id z).neg.const_add 1).congr_deriv (by ring))
  refine (dA.mul dB).congr_deriv ?_
  rw [rpow_sub hA, rpow_one, rpow_sub hB, rpow_one]; unfold F
  have hk := kp.ne'; have hA' := hA.ne'; have hB' := hB.ne'; have hz1 := sub_ne_zero.mpr h1.ne
  rw [show z + 1 / k = (1 + k * z) / k by field_simp; ring]; field_simp; ring

private lemma g_eq_F {u : ℝ} (hu : u ^ 2 < 1) : g u = u ^ (29 / 19 : ℝ) * F (u ^ 2) := by
  unfold g F; rw [div_eq_mul_inv, mul_assoc, ← rpow_neg (by linarith : 0 ≤ 1 - u ^ 2)]; norm_num

private lemma g_cont : ContinuousOn g (Ico 0 1) := fun u hu => by
  have hA := akp (sq_nonneg u); have hB : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  exact (((continuousAt_id.rpow_const (Or.inr (by norm_num))).mul
    ((continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))).rpow_const (Or.inl hA.ne'))).div
    ((continuousAt_const.sub (continuousAt_id.pow 2)).rpow_const (Or.inl hB.ne'))
    (rpow_pos_of_pos hB _).ne').continuousWithinAt

private lemma g_int {b : ℝ} (h0 : 0 ≤ b) (h1 : b < 1) : IntervalIntegrable g volume 0 b :=
  (g_cont.mono fun _ hu => ⟨hu.1, lt_of_le_of_lt hu.2 h1⟩).intervalIntegrable_of_Icc h0

private lemma w_hd {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : HasDerivAt w (a * (F z - w z) / z) z := by
  have hz0 := hz.1; have hs0 := sqrt_pos.mpr hz0
  have hs1 : sqrt z < 1 := (sqrt_lt' one_pos).mpr (by simpa using hz.2)
  have hdec : HasDerivAt (fun t => decay (sqrt t)) (g (sqrt z) * (1 / (2 * sqrt z))) z :=
    (intervalIntegral.integral_hasDerivAt_right (g_int hs0.le hs1)
      ((g_cont.mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter isOpen_Ioo _ ⟨hs0, hs1⟩)
      ((g_cont.mono Ioo_subset_Ico_self).continuousAt (isOpen_Ioo.mem_nhds ⟨hs0, hs1⟩))).comp z
      (hasDerivAt_sqrt hz0.ne')
  have hpow : HasDerivAt (fun t : ℝ => 2 * a * t ^ (-a)) (2 * a * (-a * z ^ (-a - 1))) z :=
    (hasDerivAt_rpow_const (Or.inl hz0.ne')).const_mul (2 * a)
  refine ((hpow.mul hdec).congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioi_mem_nhds hz0) fun t ht => by simp [w, not_le.mpr ht])).congr_deriv ?_
  have hwz : w z = 2 * a * z ^ (-a) * decay (sqrt z) := by simp [w, not_le.mpr hz0]
  have hsp : sqrt z ^ (29 / 19 : ℝ) * (1 / sqrt z) = z ^ (a - 1) := by
    rw [sqrt_eq_rpow, ← rpow_mul hz0.le, one_div (z ^ (1 / 2 : ℝ)), ← rpow_neg hz0.le, ← rpow_add hz0]
    unfold a; norm_num
  have hgs : g (sqrt z) * (1 / (2 * sqrt z)) = (1 / 2 : ℝ) * z ^ (a - 1) * F z := by
    rw [g_eq_F (by rw [sq_sqrt hz0.le]; exact hz.2), sq_sqrt hz0.le]
    linear_combination (1 / 2 : ℝ) * F z * hsp
  have haa : z ^ (-a) * z ^ (a - 1) = z⁻¹ := by
    rw [← rpow_add hz0, show -a + (a - 1) = -1 by ring, rpow_neg_one]
  rw [hgs, rpow_sub hz0, rpow_one]
  calc 2 * a * (-a * (z ^ (-a) / z)) * decay (sqrt z) + 2 * a * z ^ (-a) * ((1 / 2 : ℝ) * z ^ (a - 1) * F z)
      = -a * (2 * a * z ^ (-a) * decay (sqrt z)) / z + a * (z ^ (-a) * z ^ (a - 1)) * F z := by ring
    _ = a * (F z - w z) / z := by rw [hwz, haa]; ring

private lemma int_rpow (e : ℝ) : ∫ u in (0 : ℝ)..e, u ^ (29 / 19 : ℝ) = e ^ (48 / 19 : ℝ) / (48 / 19 : ℝ) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => ((hasDerivAt_rpow_const (x := x) (p := 48 / 19) (Or.inr (by norm_num))).div_const (48 / 19 : ℝ)).congr_deriv (by norm_num))
    ((continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 29 / 19)).intervalIntegrable 0 e)]
  simp [zero_rpow (by norm_num : (48 / 19 : ℝ) ≠ 0)]

private lemma w_cwa : ContinuousWithinAt w (Ici 0) 0 := by
  have hw0 : w 0 = 1 := by simp [w]
  have hIoi : Tendsto w (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hF0 : ContinuousAt (fun u : ℝ => F (u ^ 2)) 0 := by
      have h0 : ContinuousAt F 0 := by
        unfold F
        exact ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow_const
          (Or.inl (by simp [k]))).mul
          ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by simp)))
      exact ContinuousAt.comp (g := F) (f := fun u : ℝ => u ^ 2) (by simpa using h0) (continuous_pow 2).continuousAt
    obtain ⟨δ₁, hδ₁, hFδ⟩ := Metric.continuousAt_iff.mp hF0 (ε / 2) (half_pos hε)
    refine ⟨min (δ₁ ^ 2) (1 / 2), lt_min (sq_pos_of_pos hδ₁) (by norm_num), fun {z} hz0 hzd => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hz0] at hzd
    have hz1 : z < 1 := lt_trans (lt_of_lt_of_le hzd (min_le_right _ _)) (by norm_num)
    set e := sqrt z
    have he0 : 0 < e := sqrt_pos.mpr hz0
    have he1 : e < 1 := (sqrt_lt' one_pos).mpr (by simpa using hz1)
    have hed : e < δ₁ := (sqrt_lt' hδ₁).mpr (lt_of_lt_of_le hzd (min_le_left _ _))
    have hea : e ^ (48 / 19 : ℝ) = z ^ a := by dsimp [e]; rw [sqrt_eq_rpow, ← rpow_mul hz0.le]; unfold a; norm_num
    have h2a : (48 / 19 : ℝ) = 2 * a := by unfold a; norm_num
    have hinv : z ^ (-a) * z ^ a = 1 := by rw [← rpow_add hz0]; simp
    have ha0 := ap.ne'
    have hnorm : ‖∫ u in (0 : ℝ)..e, u ^ (29 / 19 : ℝ) * (F (u ^ 2) - 1)‖ ≤
        ∫ u in (0 : ℝ)..e, (ε / 2) * u ^ (29 / 19 : ℝ) :=
      intervalIntegral.norm_integral_le_of_norm_le he0.le
      (Eventually.of_forall fun u hu => by
        have hFu : |F (u ^ 2) - 1| < ε / 2 := by
          simpa [Real.dist_eq, F] using hFδ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1.le]; exact lt_of_le_of_lt hu.2 hed)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg hu.1.le _)]; nlinarith [rpow_nonneg hu.1.le (29 / 19 : ℝ)])
      (((continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 29 / 19)).const_mul (ε / 2)).intervalIntegrable 0 e)
    have hrhs : ∫ u in (0 : ℝ)..e, (ε / 2) * u ^ (29 / 19 : ℝ) = (ε / 2) * (z ^ a / (2 * a)) := by
      rw [intervalIntegral.integral_const_mul, int_rpow, hea, h2a]
    have hdiff : w z - 1 = 2 * a * z ^ (-a) * ∫ u in (0 : ℝ)..e, u ^ (29 / 19 : ℝ) * (F (u ^ 2) - 1) := by
      have hcongr : ∫ u in (0 : ℝ)..e, u ^ (29 / 19 : ℝ) * (F (u ^ 2) - 1) =
          ∫ u in (0 : ℝ)..e, (g u - u ^ (29 / 19 : ℝ)) :=
        intervalIntegral.integral_congr fun u hu => by
          rw [uIcc_of_le he0.le] at hu
          rw [g_eq_F (by nlinarith [hu.1, lt_of_le_of_lt hu.2 he1])]; ring
      rw [hcongr, intervalIntegral.integral_sub (g_int he0.le he1)
        ((continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 29 / 19)).intervalIntegrable 0 e),
        int_rpow, hea, h2a]
      change _ = 2 * a * z ^ (-a) * (decay e - z ^ a / (2 * a))
      rw [show w z = 2 * a * z ^ (-a) * decay e by simp [w, not_le.mpr hz0.out, e]]
      calc 2 * a * z ^ (-a) * decay e - 1 = 2 * a * z ^ (-a) * decay e - z ^ (-a) * z ^ a := by rw [hinv]
        _ = _ := by field_simp
    have hcn : 0 ≤ 2 * a * z ^ (-a) := by have := ap; have : 0 < z := hz0; positivity
    rw [Real.dist_eq, hdiff, abs_mul, abs_of_nonneg hcn]
    calc 2 * a * z ^ (-a) * |∫ u in (0 : ℝ)..e, u ^ (29 / 19 : ℝ) * (F (u ^ 2) - 1)|
        ≤ 2 * a * z ^ (-a) * ((ε / 2) * (z ^ a / (2 * a))) := mul_le_mul_of_nonneg_left (hnorm.trans_eq hrhs) hcn
      _ = ε / 2 := by calc _ = (z ^ (-a) * z ^ a) * (ε / 2) := by field_simp
                          _ = _ := by rw [hinv, one_mul]
      _ < ε := half_lt_self hε
  rw [ContinuousWithinAt, hw0, show Ici (0 : ℝ) = insert 0 (Ioi 0) by ext; simp [le_iff_eq_or_lt, eq_comm],
    nhdsWithin_insert, tendsto_sup]
  exact ⟨(tendsto_pure_nhds w 0).mono_right (le_of_eq (by simp [hw0])), hIoi⟩

theorem OMA.solution : type_of% @OMA.S_mo_262592.main := by
  refine ⟨fun x c hx => ((orb_hd hx).const_mul c).congr_deriv (by simp only [OMA.S_mo_262592.slope]; ring),
    fun x y c => by simp only [OMA.S_mo_262592.slope, neg_sq, neg_mul, div_neg]; ring, ?_, ?_⟩
  · intro y hy
    have hr : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t => y t / orbit t) 0 x := fun x hx =>
      ((hy x hx).div (orb_hd hx.ne') (orb_pos hx.ne').ne').congr_deriv (by simp only [OMA.S_mo_262592.slope]; ring)
    obtain ⟨c, hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hr x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hr x hx).deriv)
    exact ⟨c, fun x hx => (div_eq_iff (orb_pos hx.ne').ne').mp (hc x hx)⟩
  · refine ⟨w, ⟨by simp [w], w_cwa, fun z hz => ?_⟩, ?_, ?_⟩
    · have hw1 := w_hd hz
      have hquo := (((F_hd hz.1.le hz.2).sub hw1).const_mul a).div (hasDerivAt_id z) hz.1.ne'
      have hw2 := hquo.congr_of_eventuallyEq (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hz) fun t ht => (w_hd ht).deriv)
      refine ⟨hw1.differentiableAt, hw2.differentiableAt, ?_⟩
      rw [hw2.deriv, hw1.deriv]
      dsimp only [id_eq, Pi.sub_apply]
      have hk := kp.ne'; have hz0 := hz.1.ne'; have hz1 := sub_ne_zero.mpr hz.2.ne
      have h1zk : 1 + z * k ≠ 0 := by have := kp; have := hz.1; positivity
      rw [show z + 1 / k = (1 + z * k) / k by field_simp; ring]; field_simp; ring
    · intro e he
      rcases eq_or_lt_of_le he.1 with rfl | hp
      · simp [decay, zero_rpow ap.ne']
      · have he2 := sq_pos_of_pos hp
        have hinv : (e ^ 2) ^ a * (e ^ 2) ^ (-a) = 1 := by rw [← rpow_add he2]; simp
        have ha0 := ap.ne'; unfold w; rw [if_neg (not_le.mpr he2), sqrt_sq he.1]
        calc decay e = ((e ^ 2) ^ a * (e ^ 2) ^ (-a)) * decay e := by rw [hinv, one_mul]
          _ = _ := by field_simp
    · intro v hv
      let u (z : ℝ) : ℝ := (z * deriv v z + a * v z) / F z
      have hud : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt u 0 z := fun z hz => by
        obtain ⟨hdv, hddv, hode⟩ := hv.2.2 z hz
        have hFp := (F_pos hz.1.le hz.2).ne'
        have htop : HasDerivAt (fun t => t * deriv v t + a * v t)
            (1 * deriv v z + z * deriv (deriv v) z + a * deriv v z) z :=
          ((hasDerivAt_id z).mul hddv.hasDerivAt).add (hdv.hasDerivAt.const_mul a)
        refine (htop.div (F_hd hz.1.le hz.2) hFp).congr_deriv ?_
        have hk := kp.ne'; have hz0 := hz.1.ne'; have hz1 := sub_ne_zero.mpr hz.2.ne
        have h1zk : 1 + z * k ≠ 0 := by have := kp; have := hz.1; positivity
        rw [show z + 1 / k = (1 + z * k) / k by field_simp; ring] at hode ⊢
        field_simp at hode ⊢; linear_combination hode
      obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun z hz => (hud z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hud z hz).deriv)
      let Δ (z : ℝ) : ℝ := z ^ a * v z - (C / a) * (z ^ a * w z)
      have hΔd : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt Δ 0 z := fun z hz => by
        have hz0 := hz.1
        have hzp : HasDerivAt (fun t : ℝ => t ^ a) (a * z ^ (a - 1)) z := hasDerivAt_rpow_const (Or.inl hz0.ne')
        refine ((hzp.mul (hv.2.2 z hz).1.hasDerivAt).sub ((hzp.mul (w_hd hz)).const_mul (C / a))).congr_deriv ?_
        have hzpow : z ^ a = z * z ^ (a - 1) := by rw [show z ^ a = z ^ (1 + (a - 1)) by ring_nf, rpow_add hz0, rpow_one]
        have hlin : z * deriv v z + a * v z = C * F z := (div_eq_iff (F_pos hz0.le hz.2).ne').mp (hC z hz)
        have ha0 := ap.ne'; have hz0n := hz0.ne'; rw [hzpow]
        calc _ = z ^ (a - 1) * (z * deriv v z + a * v z) - z ^ (a - 1) * (C * F z) := by field_simp; ring
          _ = 0 := by rw [hlin]; ring
      obtain ⟨K, hK⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun z hz => (hΔd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hΔd z hz).deriv)
      have hp0 : Tendsto (fun z : ℝ => z ^ a) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
        Tendsto.rpow_const_nhds_zero (tendsto_id.mono_left nhdsWithin_le_nhds) ap
      have hv0 : Tendsto v (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
        have := hv.2.1.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self); rwa [hv.1] at this
      have hw0 : Tendsto w (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
        simpa [w] using w_cwa.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      have hK0 : K = 0 := tendsto_nhds_unique
        (tendsto_const_nhds.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT one_pos) fun z hz => (hK z hz).symm))
        (by convert (hp0.mul hv0).sub ((hp0.mul hw0).const_mul (C / a)) using 1; simp)
      have hvp : ∀ z ∈ Ioo (0 : ℝ) 1, v z = (C / a) * w z := fun z hz =>
        mul_left_cancel₀ (rpow_pos_of_pos hz.1 _).ne' (by have : Δ z = 0 := hK0 ▸ hK z hz; dsimp [Δ] at this; linarith)
      have hCa : C / a = 1 := tendsto_nhds_unique (by simpa using hw0.const_mul (C / a))
        (hv0.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT one_pos) hvp))
      intro z hz
      rcases eq_or_lt_of_le hz.1 with rfl | hz0
      · rw [hv.1]; simp [w]
      · rw [hvp z ⟨hz0, hz.2⟩, hCa, one_mul]
