import OMAStatements.S_mo_453861

open OMA.S_mo_453861 MeasureTheory

private noncomputable def g (u : ℝ) : ℝ := Real.cos u / (1 + u) ^ 2

private lemma continuousOn_g : ContinuousOn g (Set.Ici 0) := by
  unfold g
  refine ContinuousOn.div Real.continuous_cos.continuousOn
    ((continuous_const.add continuous_id).pow 2).continuousOn ?_
  intro u hu
  have : (0 : ℝ) < 1 + u := by linarith [Set.mem_Ici.mp hu]
  positivity

private lemma intervalIntegrable_g {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable g volume a b :=
  (continuousOn_g.mono fun _ hu => le_trans (le_min ha hb) hu.1).intervalIntegrable

private lemma one_sub_sq_div_two_le_cos {u : ℝ} (hu : 0 ≤ u) :
    1 - u ^ 2 / 2 ≤ Real.cos u := by
  have h1 : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t := fun t ht => Real.sin_le ht
  have hmono : MonotoneOn (fun t : ℝ => Real.cos t - (1 - t ^ 2 / 2)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_cos.sub (continuous_const.sub ((continuous_id.pow 2).div_const 2))).continuousOn
    · exact (Real.differentiable_cos.sub (differentiable_const 1 |>.sub
        ((differentiable_id.pow 2).div_const 2))).differentiableOn
    · intro t ht
      have hd : HasDerivAt (fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2)) (t - Real.sin t) t := by
        have hcos := Real.hasDerivAt_cos t
        have hpoly : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t := by
          have hp := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))
          refine hp.congr_deriv ?_
          ring
        refine (hcos.sub hpoly).congr_deriv ?_
        ring
      rw [hd.deriv]
      have ht0 : 0 ≤ t := by
        rw [interior_Ici] at ht
        exact ht.le
      linarith [h1 t ht0]
  have hle := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, sub_self] at hle
  linarith

private lemma integral_g_nonneg_of_le_pi_div_two {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ Real.pi / 2) : 0 ≤ ∫ u in a..b, g u := by
  refine intervalIntegral.integral_nonneg hab fun u hu => ?_
  unfold g
  have hcos : 0 ≤ Real.cos u :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, Real.pi_pos], le_trans hu.2 hb⟩
  exact div_nonneg hcos (sq_nonneg _)

private lemma integral_g_ge_of_ge_half {A : ℝ} (hA : 1 / 2 ≤ A) :
    (1 / 20 : ℝ) ≤ ∫ u in (0 : ℝ)..A, g u := by
  by_cases hpi : A ≤ Real.pi / 2
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_g (a := 0) (b := 1 / 2) le_rfl (by norm_num))
      (intervalIntegrable_g (a := 1 / 2) (b := A) (by norm_num) (by linarith)) (f := g)
    rw [← hsplit]
    have h2 : 0 ≤ ∫ u in (1 / 2 : ℝ)..A, g u :=
      integral_g_nonneg_of_le_pi_div_two (by norm_num) hA hpi
    have h1 : (1 / 20 : ℝ) ≤ ∫ u in (0 : ℝ)..(1 / 2 : ℝ), g u := by
      have hmono : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), (2 / 9 : ℝ) ≤ ∫ u in (0 : ℝ)..(1 / 2 : ℝ), g u := by
        refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
          (intervalIntegrable_g le_rfl (by norm_num)) fun u hu => ?_
        unfold g
        have hcos : (1 / 2 : ℝ) ≤ Real.cos u := by
          have := one_sub_sq_div_two_le_cos hu.1
          nlinarith [hu.1, hu.2]
        have hden : (1 + u) ^ 2 ≤ (9 / 4 : ℝ) := by nlinarith [hu.1, hu.2]
        have hpos : (0 : ℝ) < (1 + u) ^ 2 := by nlinarith [hu.1]
        rw [le_div_iff₀ hpos]
        nlinarith
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      linarith
    linarith
  · push Not at hpi
    have hpi_gt1 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_g (a := 0) (b := 1) le_rfl (by norm_num))
      (intervalIntegrable_g (a := 1) (b := Real.pi / 2) (by norm_num) (by linarith)) (f := g)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_g (a := 0) (b := Real.pi / 2) le_rfl (by linarith))
      (intervalIntegrable_g (a := Real.pi / 2) (b := A) (by linarith) (by linarith)) (f := g)
    rw [← hsplit2, ← hsplit1]
    have hmid : 0 ≤ ∫ u in (1 : ℝ)..(Real.pi / 2), g u :=
      integral_g_nonneg_of_le_pi_div_two (by norm_num) hpi_gt1 le_rfl
    have hleft : (44 / 100 : ℝ) ≤ ∫ u in (0 : ℝ)..(1 : ℝ), g u := by
      let F : ℝ → ℝ := fun u => -u / 2 + Real.log (1 + u) - (2 * (1 + u))⁻¹
      let f0 : ℝ → ℝ := fun u => (1 - u ^ 2 / 2) / (1 + u) ^ 2
      have hderivF : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (f0 u) u := by
        intro u hu
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        have h1u : (0 : ℝ) < 1 + u := by linarith [hu.1]
        have hd1 : HasDerivAt (fun s : ℝ => -s / 2) (-1 / 2) u :=
          ((hasDerivAt_id u).neg).div_const 2
        have hd2 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((1 + u)⁻¹) u := by
          have := ((hasDerivAt_id u).const_add 1).log h1u.ne'
          simpa using this
        have hd3 : HasDerivAt (fun s : ℝ => (2 * (1 + s))⁻¹)
            (-2 / (2 * (1 + u)) ^ 2) u := by
          have hlin : HasDerivAt (fun s : ℝ => 2 * (1 + s)) 2 u := by
            simpa using ((hasDerivAt_id u).const_add 1).const_mul 2
          exact hlin.inv (by positivity : 2 * (1 + u) ≠ 0)
        refine ((hd1.add hd2).sub hd3).congr_deriv ?_
        dsimp only [f0]
        field_simp [h1u.ne']
        ring
      have hf0_int : IntervalIntegrable f0 volume 0 1 := by
        refine (ContinuousOn.div
          (continuous_const.sub ((continuous_id.pow 2).div_const 2)).continuousOn
          ((continuous_const.add continuous_id).pow 2).continuousOn ?_).intervalIntegrable
        intro u hu
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        have h1u : (0 : ℝ) < 1 + u := by linarith [hu.1]
        exact pow_ne_zero 2 h1u.ne'
      have hftc : ∫ u in (0 : ℝ)..(1 : ℝ), f0 u = F 1 - F 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderivF hf0_int
      have hmono : ∫ u in (0 : ℝ)..(1 : ℝ), f0 u ≤ ∫ u in (0 : ℝ)..(1 : ℝ), g u := by
        refine intervalIntegral.integral_mono_on (by norm_num) hf0_int
          (intervalIntegrable_g le_rfl (by norm_num)) fun u hu => ?_
        exact div_le_div_of_nonneg_right (one_sub_sq_div_two_le_cos hu.1) (sq_nonneg _)
      have hFval : F 1 - F 0 = Real.log 2 - 1 / 4 := by
        dsimp only [F]
        norm_num
        ring
      have hlog2 := Real.log_two_gt_d9
      linarith
    have hright : -(39 / 100 : ℝ) ≤ ∫ u in (Real.pi / 2)..A, g u := by
      let G : ℝ → ℝ := fun u => (1 + u)⁻¹
      let f1 : ℝ → ℝ := fun u => -1 / (1 + u) ^ 2
      have hderivG : ∀ u ∈ Set.uIcc (Real.pi / 2) A, HasDerivAt G (f1 u) u := by
        intro u hu
        rw [Set.uIcc_of_le hpi.le] at hu
        have h1u : (0 : ℝ) < 1 + u := by linarith [hu.1, Real.pi_pos]
        exact ((hasDerivAt_id u).const_add 1).inv h1u.ne'
      have hf1_int : IntervalIntegrable f1 volume (Real.pi / 2) A := by
        refine (ContinuousOn.div continuousOn_const
          ((continuous_const.add continuous_id).pow 2).continuousOn ?_).intervalIntegrable
        intro u hu
        rw [Set.uIcc_of_le hpi.le] at hu
        have h1u : (0 : ℝ) < 1 + u := by linarith [hu.1, Real.pi_pos]
        exact pow_ne_zero 2 h1u.ne'
      have hftc : ∫ u in (Real.pi / 2)..A, f1 u = G A - G (Real.pi / 2) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderivG hf1_int
      have hmono : ∫ u in (Real.pi / 2)..A, f1 u ≤ ∫ u in (Real.pi / 2)..A, g u := by
        refine intervalIntegral.integral_mono_on hpi.le hf1_int
          (intervalIntegrable_g (by linarith) (by linarith)) fun u _ => ?_
        dsimp only [f1, g]
        exact div_le_div_of_nonneg_right (Real.neg_one_le_cos u) (sq_nonneg _)
      have hGA : (0 : ℝ) ≤ G A := by
        dsimp only [G]
        have : (0 : ℝ) < 1 + A := by linarith [Real.pi_pos]
        positivity
      have hGpi : G (Real.pi / 2) ≤ (39 / 100 : ℝ) := by
        dsimp only [G]
        have hpi2 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
        have hden : (0 : ℝ) < 1 + Real.pi / 2 := by linarith
        rw [inv_eq_one_div, div_le_iff₀ hden]
        linarith
      linarith
    linarith

private lemma integral_g_nonneg_all {A : ℝ} (hA : 0 ≤ A) :
    0 ≤ ∫ u in (0 : ℝ)..A, g u := by
  by_cases hpi : A ≤ Real.pi / 2
  · exact integral_g_nonneg_of_le_pi_div_two le_rfl hA hpi
  · push Not at hpi
    have hge : 1 / 2 ≤ A := by linarith [Real.pi_gt_three]
    linarith [integral_g_ge_of_ge_half hge]

private lemma re_K_eq (l x y : ℝ) : (K l x y).re = g (l * |x - y|) := by
  unfold K g
  rw [Complex.mul_re]
  have hinv_re : ((((1 + l * |x - y|) ^ 2 : ℝ) : ℂ)⁻¹).re = ((1 + l * |x - y|) ^ 2)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
  have hinv_im : ((((1 + l * |x - y|) ^ 2 : ℝ) : ℂ)⁻¹).im = 0 := by
    rw [← Complex.ofReal_inv, Complex.ofReal_im]
  rw [hinv_re, hinv_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, div_eq_inv_mul]

private lemma continuous_K_right (l x : ℝ) (hl : 0 < l) :
    Continuous (fun y : ℝ => K l x y) := by
  unfold K
  have hpos : ∀ y : ℝ, (((1 + l * |x - y|) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    intro y
    rw [Complex.ofReal_ne_zero]
    have : 0 < 1 + l * |x - y| := by positivity
    positivity
  refine Continuous.mul ?_ ?_
  · exact (Complex.continuous_ofReal.comp
      (((continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id).abs)).pow 2))).inv₀ hpos
  · exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.sub continuous_id).abs)).mul continuous_const)

private lemma continuous_K_left (l y : ℝ) (hl : 0 < l) :
    Continuous (fun x : ℝ => K l x y) := by
  unfold K
  have hpos : ∀ x : ℝ, (((1 + l * |x - y|) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    intro x
    rw [Complex.ofReal_ne_zero]
    have : 0 < 1 + l * |x - y| := by positivity
    positivity
  refine Continuous.mul ?_ ?_
  · exact (Complex.continuous_ofReal.comp
      (((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).abs)).pow 2))).inv₀ hpos
  · exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.sub continuous_const).abs)).mul continuous_const)

private lemma integral_g_left {l x : ℝ} (hl0 : 0 < l) (hx : 0 ≤ x) :
    ∫ y in (0 : ℝ)..x, g (l * |x - y|) = (1 / l) * ∫ u in (0 : ℝ)..(l * x), g u := by
  have hcongr : Set.EqOn (fun y => g (l * |x - y|)) (fun y => g (l * (x - y))) (Set.uIcc 0 x) := by
    intro y hy
    rw [Set.uIcc_of_le hx] at hy
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
  rw [intervalIntegral.integral_congr hcongr]
  have hsub := intervalIntegral.integral_comp_sub_left (fun t => g (l * t)) x (a := 0) (b := x)
  simp only [sub_zero, sub_self] at hsub
  rw [hsub]
  have hmul := intervalIntegral.integral_comp_mul_left g hl0.ne' (a := 0) (b := x)
  simp only [mul_zero, smul_eq_mul] at hmul
  rw [hmul, one_div]

private lemma integral_g_right {l x : ℝ} (hl0 : 0 < l) (hx : x ≤ 1) :
    ∫ y in x..1, g (l * |x - y|) = (1 / l) * ∫ u in (0 : ℝ)..(l * (1 - x)), g u := by
  have hcongr : Set.EqOn (fun y => g (l * |x - y|)) (fun y => g (l * (y - x))) (Set.uIcc x 1) := by
    intro y hy
    rw [Set.uIcc_of_le hx] at hy
    dsimp only
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1)]
  rw [intervalIntegral.integral_congr hcongr]
  have hsub := intervalIntegral.integral_comp_sub_right (fun t => g (l * t)) x (a := x) (b := 1)
  simp only [sub_self] at hsub
  rw [hsub]
  have hmul := intervalIntegral.integral_comp_mul_left g hl0.ne' (a := 0) (b := 1 - x)
  simp only [mul_zero, smul_eq_mul] at hmul
  rw [hmul, one_div]

private lemma re_integral_K {l x : ℝ} (hl0 : 0 < l) :
    (∫ y in (0 : ℝ)..1, K l x y).re = ∫ y in (0 : ℝ)..1, g (l * |x - y|) := by
  have hK_cont : Continuous (fun y : ℝ => K l x y) := continuous_K_right l x hl0
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hint : IntegrableOn (fun y : ℝ => K l x y) (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp (hK_cont.intervalIntegrable 0 1)
  change RCLike.re (∫ y in Set.Ioc 0 1, K l x y ∂volume) = _
  rw [← integral_re hint]
  exact setIntegral_congr_fun measurableSet_Ioc fun y _ => re_K_eq l x y

private lemma pointwise_lower_bound {l : ℝ} (hl : 1 < l) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 20 : ℝ) / l ≤ ‖∫ y in (0 : ℝ)..1, K l x y * 1‖ := by
  have hl0 : 0 < l := by linarith
  simp only [mul_one]
  have hre_le : (∫ y in (0 : ℝ)..1, K l x y).re ≤ ‖∫ y in (0 : ℝ)..1, K l x y‖ :=
    Complex.re_le_norm _
  have hsplit : ∫ y in (0 : ℝ)..1, g (l * |x - y|) =
      (∫ y in (0 : ℝ)..x, g (l * |x - y|)) + ∫ y in x..1, g (l * |x - y|) := by
    have hc : Continuous (fun y : ℝ => g (l * |x - y|)) := by
      refine continuousOn_g.comp_continuous
        (continuous_const.mul (continuous_const.sub continuous_id).abs) fun y => ?_
      simp only [Set.mem_Ici]
      positivity
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x 1)).symm
  have hsum_ge : (1 / 20 : ℝ) ≤
      (∫ u in (0 : ℝ)..(l * x), g u) + ∫ u in (0 : ℝ)..(l * (1 - x)), g u := by
    have h1 : 0 ≤ l * x := mul_nonneg hl0.le hx.1
    have h2 : 0 ≤ l * (1 - x) := mul_nonneg hl0.le (sub_nonneg.mpr hx.2)
    by_cases hcase : 1 / 2 ≤ l * x
    · have ha := integral_g_ge_of_ge_half hcase
      have hb := integral_g_nonneg_all h2
      linarith
    · have hcase2 : 1 / 2 ≤ l * (1 - x) := by linarith
      have ha := integral_g_nonneg_all h1
      have hb := integral_g_ge_of_ge_half hcase2
      linarith
  have hcomb : (1 / 20 : ℝ) / l ≤ (∫ y in (0 : ℝ)..1, K l x y).re := by
    rw [re_integral_K hl0, hsplit, integral_g_left hl0 hx.1, integral_g_right hl0 hx.2, ← mul_add,
        div_eq_inv_mul, ← one_div]
    exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  exact le_trans hcomb hre_le

theorem OMA.solution : type_of% @OMA.S_mo_453861.main := by
  refine ⟨1 / 20, by norm_num, fun l hl => ?_⟩
  refine ⟨fun _ => (1 : ℂ), measurable_const, fun _ => by simp, ?_⟩
  have hl0 : 0 < l := by linarith
  have hcont_int : Continuous (fun x : ℝ => ‖∫ y in (0 : ℝ)..1, K l x y * 1‖) := by
    have h1 : Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..1, K l x y * 1) := by
      simp_rw [mul_one, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine continuous_of_dominated (bound := fun _ : ℝ => (1 : ℝ)) ?_ ?_ ?_ ?_
      · intro x
        exact (continuous_K_right l x hl0).aestronglyMeasurable
      · intro x
        filter_upwards with y
        unfold K
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (sq_nonneg _)]
        have hge : (1 : ℝ) ≤ (1 + l * |x - y|) ^ 2 := by
          have : 0 ≤ l * |x - y| := by positivity
          nlinarith
        exact inv_le_one_of_one_le₀ hge
      · exact integrableOn_const (hs := by simp)
      · filter_upwards with y
        exact continuous_K_left l y hl0
    exact h1.norm
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    intervalIntegrable_const (hcont_int.intervalIntegrable 0 1)
    (fun x hx => pointwise_lower_bound hl hx)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hmono
  exact hmono
