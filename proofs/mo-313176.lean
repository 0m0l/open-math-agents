import OMAStatements.S_mo_313176
import Mathlib

namespace OMA.MO313176

open Filter Topology Set

noncomputable def w (t : ℝ) : ℝ := 3 + max t 0

noncomputable def h (t : ℝ) : ℝ := Real.log (w t) / w t + Real.exp (-t)

noncomputable def f (t : ℝ) : ℝ := ∫ x in (0:ℝ)..t, h x

noncomputable def H (t : ℝ) : ℝ := ∫ x in (0:ℝ)..t, Real.exp (f x)

lemma w_ge (t : ℝ) : 3 ≤ w t := by
  unfold w
  have := le_max_right t 0
  linarith

lemma w_pos (t : ℝ) : 0 < w t := by
  have := w_ge t
  linarith

lemma w_mono : Monotone w := fun a b hab => by
  unfold w
  have := max_le_max hab (le_refl (0:ℝ))
  linarith

lemma w_cont : Continuous w := by
  unfold w
  fun_prop

lemma h_cont : Continuous h := by
  unfold h
  have h1 : Continuous (fun t => Real.log (w t)) := w_cont.log (fun t => (w_pos t).ne')
  exact (h1.div w_cont (fun t => (w_pos t).ne')).add (by fun_prop)

lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have := Real.exp_one_lt_d9
  linarith

lemma log_w_ge (t : ℝ) : 1 ≤ Real.log (w t) := by
  rw [Real.le_log_iff_exp_le (w_pos t)]
  exact exp_one_le_three.trans (w_ge t)

lemma h_pos (t : ℝ) : 0 < h t := by
  unfold h
  have h1 := div_nonneg (by linarith [log_w_ge t] : 0 ≤ Real.log (w t)) (w_pos t).le
  have h2 := Real.exp_pos (-t)
  linarith

lemma h_anti : StrictAnti h := by
  have h1 : Antitone (fun t => Real.log (w t) / w t) := by
    intro a b hab
    exact Real.log_div_self_antitoneOn (exp_one_le_three.trans (w_ge a))
      (exp_one_le_three.trans (w_ge b)) (w_mono hab)
  have h2 : StrictAnti (fun t : ℝ => Real.exp (-t)) :=
    fun a b hab => Real.exp_lt_exp.mpr (by linarith)
  exact h1.add_strictAnti h2

lemma f_hasDeriv (t : ℝ) : HasDerivAt f (h t) t :=
  (h_cont.integral_hasStrictDerivAt 0 t).hasDerivAt

lemma f_diff : Differentiable ℝ f := fun t => (f_hasDeriv t).differentiableAt

lemma f_deriv : deriv f = h := funext fun t => (f_hasDeriv t).deriv

lemma f_cont : Continuous f := f_diff.continuous

lemma f_zero : f 0 = 0 := by simp [f]

lemma f_strictMono : StrictMono f := strictMono_of_deriv_pos (by rw [f_deriv]; exact h_pos)

lemma f_concave : StrictConcaveOn ℝ univ f := by
  apply StrictAntiOn.strictConcaveOn_of_deriv convex_univ f_cont.continuousOn
  rw [f_deriv]
  exact h_anti.strictAntiOn _

lemma H_hasDeriv (t : ℝ) : HasDerivAt H (Real.exp (f t)) t :=
  (f_cont.rexp.integral_hasStrictDerivAt 0 t).hasDerivAt

lemma H_diff : Differentiable ℝ H := fun t => (H_hasDeriv t).differentiableAt

lemma H_cont : Continuous H := H_diff.continuous

lemma H_zero : H 0 = 0 := by simp [H]

lemma H_strictMono : StrictMono H :=
  strictMono_of_deriv_pos (fun t => by rw [(H_hasDeriv t).deriv]; exact Real.exp_pos _)

lemma h_tendsto : Tendsto h atTop (𝓝 0) := by
  have hw : Tendsto w atTop atTop :=
    tendsto_atTop_mono (fun t => show t ≤ w t by unfold w; have := le_max_left t 0; linarith) tendsto_id
  have h1 : Tendsto (fun t => Real.log (w t) / w t) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hw
    simpa [Function.comp_def] using this
  have h2 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have h3 := h1.add h2
  rw [add_zero] at h3
  exact h3

lemma th_tendsto : Tendsto (fun t => t * h t) atTop atTop := by
  have h1 : Tendsto (fun t : ℝ => (1/2) * Real.log t) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_ge_atTop (3:ℝ)] with t ht
  have hw : w t = 3 + t := by unfold w; rw [max_eq_left (by linarith)]
  have hlog : Real.log t ≤ Real.log (3 + t) := Real.log_le_log (by linarith) (by linarith)
  have hlogpos : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have e : t * h t = t / (3 + t) * Real.log (3 + t) + t * Real.exp (-t) := by
    unfold h
    rw [hw]
    field_simp
  rw [e]
  have h3 : (1:ℝ)/2 ≤ t / (3 + t) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have h4 : 0 ≤ t * Real.exp (-t) := mul_nonneg (by linarith) (Real.exp_pos _).le
  nlinarith

lemma key (t : ℝ) (ht : 432 ≤ t) : Real.exp (f t) ≤ H (3 * t / 4) := by
  set x := 2 * t / 3 with hx
  have hx0 : 0 ≤ x := by rw [hx]; linarith
  have s1 : f t - f x ≤ h x * (t - x) := by
    refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc x t) f_cont.continuousOn
      f_diff.differentiableOn ?_ x (left_mem_Icc.mpr (by rw [hx]; linarith)) t
      (right_mem_Icc.mpr (by rw [hx]; linarith)) (by rw [hx]; linarith)
    intro y hy
    rw [interior_Icc] at hy
    rw [f_deriv]
    exact h_anti.antitone hy.1.le
  have hwx : w x = 3 + x := by unfold w; rw [max_eq_left hx0]
  have s2 : h x * (t - x) ≤ (1/2) * Real.log (3 + x) + 1/2 := by
    have htx : t - x = x / 2 := by rw [hx]; ring
    rw [htx]
    unfold h
    rw [hwx]
    have hlog : 0 ≤ Real.log (3 + x) := Real.log_nonneg (by linarith)
    have e1 : Real.log (3 + x) / (3 + x) * (x / 2) ≤ (1/2) * Real.log (3 + x) := by
      have e : Real.log (3 + x) / (3 + x) * (x / 2)
          = (1/2) * Real.log (3 + x) * (x / (3 + x)) := by field_simp
      rw [e]
      have : x / (3 + x) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      nlinarith
    have e2 : Real.exp (-x) * (x / 2) ≤ 1/2 := by
      have : x * Real.exp (-x) ≤ 1 := by
        have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos x)]
        linarith
      nlinarith
    linarith [add_mul (Real.log (3 + x) / (3 + x)) (Real.exp (-x)) (x / 2)]
  have s3 : (1/2) * Real.log (3 + x) + 1/2 ≤ Real.log (t / 12) := by
    have a1 : Real.log (3 + x) ≤ Real.log t :=
      Real.log_le_log (by linarith) (by rw [hx]; linarith)
    have a2 : Real.log (Real.exp 1 * t) = 1 + Real.log t := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
    have a3 : Real.log ((t / 12) ^ 2) = 2 * Real.log (t / 12) := by
      rw [Real.log_pow]
      norm_num
    have a4 : Real.log (Real.exp 1 * t) ≤ Real.log ((t / 12) ^ 2) := by
      apply Real.log_le_log (mul_pos (Real.exp_pos 1) (by linarith))
      have := exp_one_le_three
      nlinarith
    linarith
  have s4 : Real.exp (f x) * (3 * t / 4 - x) ≤ H (3 * t / 4) - H x := by
    refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc x (3 * t / 4)) H_cont.continuousOn
      H_diff.differentiableOn ?_ x (left_mem_Icc.mpr (by rw [hx]; linarith)) _
      (right_mem_Icc.mpr (by rw [hx]; linarith)) (by rw [hx]; linarith)
    intro y hy
    rw [interior_Icc] at hy
    rw [(H_hasDeriv y).deriv]
    exact Real.exp_le_exp.mpr (f_strictMono.monotone hy.1.le)
  have s5 : 0 ≤ H x := by
    rw [← H_zero]
    exact H_strictMono.monotone hx0
  have s6 : 3 * t / 4 - x = t / 12 := by rw [hx]; ring
  have s7 : Real.exp (f t) ≤ Real.exp (f x) * (t / 12) := by
    have : f t ≤ f x + Real.log (t / 12) := by linarith
    calc Real.exp (f t) ≤ Real.exp (f x + Real.log (t / 12)) := Real.exp_le_exp.mpr this
      _ = Real.exp (f x) * (t / 12) := by rw [Real.exp_add, Real.exp_log (by linarith)]
  rw [s6] at s4
  linarith

lemma f_tendsto : Tendsto f atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ th_tendsto
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc 0 t) f_cont.continuousOn
      f_diff.differentiableOn (C := h t) (by
        intro y hy
        rw [interior_Icc] at hy
        rw [f_deriv]
        exact h_anti.antitone hy.2.le) 0 (left_mem_Icc.mpr ht) t (right_mem_Icc.mpr ht) ht
  rw [f_zero] at this
  simp only [sub_zero] at this
  linarith [mul_comm t (h t)]

lemma F_surj (s : ℝ) (hs : 1 ≤ s) : ∃ t, (fun t => Real.exp (f t)) t = s := by
  have hF : Tendsto (fun t => Real.exp (f t)) atTop atTop := Real.tendsto_exp_atTop.comp f_tendsto
  obtain ⟨t1, h1, h2⟩ := ((tendsto_atTop.mp hF s).and (eventually_ge_atTop (0:ℝ))).exists
  have hmem : s ∈ Icc (Real.exp (f 0)) (Real.exp (f t1)) := by
    rw [f_zero, Real.exp_zero]
    exact ⟨hs, h1⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc h2 f_cont.rexp.continuousOn hmem
  exact ⟨t, ht⟩

lemma H_surj (s : ℝ) (hs : 0 ≤ s) : ∃ u, H u = s := by
  have h1 : (1:ℝ) * (s - 0) ≤ H s - H 0 := by
    refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc 0 s) H_cont.continuousOn
      H_diff.differentiableOn ?_ 0 (left_mem_Icc.mpr hs) s (right_mem_Icc.mpr hs) hs
    intro y hy
    rw [interior_Icc] at hy
    rw [(H_hasDeriv y).deriv, ← Real.exp_zero, ← f_zero]
    exact Real.exp_le_exp.mpr (f_strictMono.monotone hy.1.le)
  have hmem : s ∈ Icc (H 0) (H s) := by
    rw [H_zero] at h1 ⊢
    exact ⟨hs, by linarith⟩
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc hs H_cont.continuousOn hmem
  exact ⟨u, hu⟩

end OMA.MO313176

open Filter Topology Set OMA.MO313176 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313176.main) := by
  intro hmain
  have hF : ∀ᶠ s : ℝ in atTop,
      Real.exp (f (Function.invFun (fun t => Real.exp (f t)) s)) = s := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
    exact Function.invFun_eq (f := fun t => Real.exp (f t)) (F_surj s hs)
  have hH : ∀ᶠ s : ℝ in atTop, H (Function.invFun H s) = s := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    exact Function.invFun_eq (H_surj s hs)
  have hlim := hmain f H f_concave f_diff (by rw [f_deriv]; exact h_pos)
    (by rw [f_deriv]; exact h_tendsto) (by rw [f_deriv]; exact th_tendsto) H_hasDeriv _ _ hF hH
  have hev : ∀ᶠ s : ℝ in atTop,
      (4:ℝ)/5 < Function.invFun H s / Function.invFun (fun t => Real.exp (f t)) s :=
    hlim.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨s, h1, h2, h3, h4⟩ :=
    (hev.and (hF.and (hH.and (eventually_gt_atTop (Real.exp (f 432)))))).exists
  set t := Function.invFun (fun t => Real.exp (f t)) s with ht
  set u := Function.invFun H s with hu
  have ht432 : 432 < t := by
    by_contra hcon
    have hcon := not_lt.mp hcon
    have : Real.exp (f t) ≤ Real.exp (f 432) := Real.exp_le_exp.mpr (f_strictMono.monotone hcon)
    linarith
  have hk := key t ht432.le
  have hle : H u ≤ H (3 * t / 4) := by linarith
  have hut : u ≤ 3 * t / 4 := H_strictMono.le_iff_le.mp hle
  have : u / t ≤ 3 / 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith
