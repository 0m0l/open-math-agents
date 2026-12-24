import OMAStatements.S_mo_296883

open Set Filter Metric Real
open scoped Topology

private noncomputable def phiPos (y : ℝ) : ℝ :=
  if y ≤ 0 then 0
  else if y ≤ 1 / 2 then exp (-1 / y ^ 2)
  else exp (-4) + 16 * exp (-4) * (y - 1 / 2) + (y - 1 / 2) ^ 2

private noncomputable def phi (y : ℝ) : ℝ := phiPos |y|

private noncomputable def phiDerivPos (y : ℝ) : ℝ :=
  if y ≤ 0 then 0
  else if y ≤ 1 / 2 then 2 * exp (-1 / y ^ 2) / y ^ 3
  else 16 * exp (-4) + 2 * (y - 1 / 2)

private noncomputable def phiDeriv (y : ℝ) : ℝ :=
  if 0 ≤ y then phiDerivPos y else -phiDerivPos (-y)

private lemma phi_zero : phi 0 = 0 := by
  simp [phi, phiPos]

private lemma phi_neg (y : ℝ) : phi (-y) = phi y := by
  simp [phi]

private lemma phi_eq_phiPos {y : ℝ} (hy : 0 ≤ y) : phi y = phiPos y := by
  simp [phi, abs_of_nonneg hy]

private lemma phi_eq_exp {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1 / 2) :
    phi y = exp (-1 / y ^ 2) := by
  rw [phi_eq_phiPos hy0.le, phiPos, if_neg (not_le.mpr hy0), if_pos hy1]

private lemma phi_eq_quad {y : ℝ} (hy1 : 1 / 2 ≤ y) :
    phi y = exp (-4) + 16 * exp (-4) * (y - 1 / 2) + (y - 1 / 2) ^ 2 := by
  rw [phi_eq_phiPos (by linarith), phiPos, if_neg (not_le.mpr (by linarith : (0 : ℝ) < y))]
  by_cases h : y = 1 / 2
  · subst h
    rw [if_pos le_rfl]
    norm_num
  · have hgt := lt_of_le_of_ne hy1 (Ne.symm h)
    rw [if_neg (not_le.mpr hgt)]

private lemma phiDeriv_zero : phiDeriv 0 = 0 := by
  simp [phiDeriv, phiDerivPos]

private lemma phiDeriv_neg (y : ℝ) : phiDeriv (-y) = -phiDeriv y := by
  by_cases hy : y = 0
  · subst hy; simp [phiDeriv_zero]
  · rcases lt_or_gt_of_ne hy with h | h
    · rw [phiDeriv, if_pos (by linarith), phiDeriv, if_neg (not_le.mpr h), neg_neg]
    · rw [phiDeriv, if_neg (by linarith), phiDeriv, if_pos h.le, neg_neg]

private lemma phiDeriv_eq_exp {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1 / 2) :
    phiDeriv y = 2 * exp (-1 / y ^ 2) / y ^ 3 := by
  rw [phiDeriv, if_pos hy0.le, phiDerivPos, if_neg (not_le.mpr hy0), if_pos hy1]

private lemma phiDeriv_eq_lin {y : ℝ} (hy1 : 1 / 2 ≤ y) :
    phiDeriv y = 16 * exp (-4) + 2 * (y - 1 / 2) := by
  rw [phiDeriv, if_pos (by linarith), phiDerivPos,
    if_neg (not_le.mpr (by linarith : (0 : ℝ) < y))]
  by_cases h : y = 1 / 2
  · subst h
    rw [if_pos le_rfl]
    norm_num
    ring
  · have hgt := lt_of_le_of_ne hy1 (Ne.symm h)
    rw [if_neg (not_le.mpr hgt)]

private lemma phi_nonneg (y : ℝ) : 0 ≤ phi y := by
  have h : ∀ t : ℝ, 0 ≤ t → 0 ≤ phi t := by
    intro t ht
    by_cases h0 : t = 0
    · subst h0; simp [phi_zero]
    · have hpos := lt_of_le_of_ne ht (Ne.symm h0)
      by_cases h1 : t ≤ 1 / 2
      · rw [phi_eq_exp hpos h1]; positivity
      · rw [phi_eq_quad (le_of_not_ge h1)]
        have : 0 ≤ t - 1 / 2 := by linarith
        positivity
  simpa [phi] using h |y| (abs_nonneg y)

private lemma exp_neg_inv_sq_le_sq {y : ℝ} (hy : 0 < y) :
    exp (-1 / y ^ 2) ≤ y ^ 2 := by
  have h1 : 1 / y ^ 2 ≤ exp (1 / y ^ 2) := by
    linarith [add_one_le_exp (1 / y ^ 2)]
  have h2 : exp (-1 / y ^ 2) = (exp (1 / y ^ 2))⁻¹ := by
    rw [← exp_neg]; congr 1; ring
  rw [h2]
  have hpos : 0 < 1 / y ^ 2 := by positivity
  calc
    (exp (1 / y ^ 2))⁻¹ ≤ (1 / y ^ 2)⁻¹ := inv_anti₀ hpos h1
    _ = y ^ 2 := by field_simp

private lemma exp_neg_inv_sq_div_cube_le {y : ℝ} (hy : 0 < y) :
    2 * exp (-1 / y ^ 2) / y ^ 3 ≤ 4 * y := by
  have h1 :=
    pow_div_factorial_le_exp (1 / y ^ 2) (by positivity) 2
  have h2 : 1 / (2 * y ^ 4) ≤ exp (1 / y ^ 2) := by
    calc
      1 / (2 * y ^ 4) = (1 / y ^ 2) ^ 2 / (Nat.factorial 2 : ℝ) := by
        simp [Nat.factorial]; ring
      _ ≤ exp (1 / y ^ 2) := h1
  have h3 : exp (-1 / y ^ 2) ≤ 2 * y ^ 4 := by
    have heq : exp (-1 / y ^ 2) = (exp (1 / y ^ 2))⁻¹ := by
      rw [← exp_neg]; congr 1; ring
    rw [heq]
    have hpos : 0 < 1 / (2 * y ^ 4) := by positivity
    calc
      (exp (1 / y ^ 2))⁻¹ ≤ (1 / (2 * y ^ 4))⁻¹ := inv_anti₀ hpos h2
      _ = 2 * y ^ 4 := by field_simp
  have h4 : 2 * exp (-1 / y ^ 2) ≤ 4 * y ^ 4 := by linarith
  calc
    2 * exp (-1 / y ^ 2) / y ^ 3 ≤ (4 * y ^ 4) / y ^ 3 :=
      div_le_div_of_nonneg_right h4 (by positivity)
    _ = 4 * y := by field_simp

private lemma hasDerivAt_exp_neg_inv_sq {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun t : ℝ => exp (-1 / t ^ 2)) (2 * exp (-1 / y ^ 2) / y ^ 3) y := by
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
    have h := hasDerivAt_pow 2 y
    norm_num at h
    exact h
  have hinv : HasDerivAt (fun t : ℝ => -1 / t ^ 2) (2 / y ^ 3) y := by
    have h1 := (hasDerivAt_const y (-1 : ℝ)).div hsq (pow_ne_zero 2 hy)
    refine h1.congr_deriv ?_
    field_simp
    ring
  refine hinv.exp.congr_deriv ?_
  ring

private lemma hasDerivAt_phi_zero : HasDerivAt phi 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hmem : Metric.ball (0 : ℝ) (min (1 / 2) ε) ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min (by norm_num) hε))
  filter_upwards [hmem] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have ht1 : |t| < 1 / 2 := lt_of_lt_of_le ht (min_le_left _ _)
  have ht2 : |t| < ε := lt_of_lt_of_le ht (min_le_right _ _)
  rw [Real.dist_eq, sub_zero, zero_add, phi_zero, sub_zero, smul_eq_mul, abs_mul, abs_inv]
  by_cases h0 : t = 0
  · subst h0; simpa using hε
  · have habs : 0 < |t| := abs_pos.mpr h0
    have hphi : phi t = exp (-1 / |t| ^ 2) := by
      have := phi_eq_exp habs ht1.le
      simpa [phi] using this
    rw [hphi, abs_of_pos (exp_pos _)]
    have hle : exp (-1 / |t| ^ 2) ≤ |t| ^ 2 := exp_neg_inv_sq_le_sq habs
    calc
      |t|⁻¹ * exp (-1 / |t| ^ 2) ≤ |t|⁻¹ * |t| ^ 2 :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      _ = |t| := by field_simp
      _ < ε := ht2

private lemma hasDerivAt_quad (y : ℝ) :
    HasDerivAt (fun t : ℝ => exp (-4) + 16 * exp (-4) * (t - 1 / 2) + (t - 1 / 2) ^ 2)
      (16 * exp (-4) + 2 * (y - 1 / 2)) y := by
  have h1 : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 y :=
    (hasDerivAt_id y).sub_const (1 / 2)
  have ha := (hasDerivAt_const y (exp (-4))).add (h1.const_mul (16 * exp (-4)))
  have hb := h1.pow 2
  refine (ha.add hb).congr_deriv ?_
  norm_num

private lemma hasDerivAt_phi_pos {y : ℝ} (hy : 0 < y) : HasDerivAt phi (phiDeriv y) y := by
  rcases lt_trichotomy y (1 / 2) with hlt | rfl | hgt
  · rw [phiDeriv_eq_exp hy hlt.le]
    have hev : phi =ᶠ[𝓝 y] (fun t => exp (-1 / t ^ 2)) := by
      filter_upwards [Ioo_mem_nhds hy hlt] with t ht
      exact phi_eq_exp ht.1 ht.2.le
    exact (hasDerivAt_exp_neg_inv_sq hy.ne').congr_of_eventuallyEq hev
  · rw [phiDeriv_eq_lin le_rfl]
    have hL : HasDerivWithinAt phi (16 * exp (-4) + 2 * (1 / 2 - 1 / 2)) (Iic (1 / 2)) (1 / 2) := by
      have hev : EqOn phi (fun t => exp (-1 / t ^ 2)) (Ioc 0 (1 / 2)) :=
        fun t ht => phi_eq_exp ht.1 ht.2
      have hmem : Ioc (0 : ℝ) (1 / 2) ∈ 𝓝[≤] (1 / 2) := Ioc_mem_nhdsLE (by norm_num)
      have hd : HasDerivWithinAt _ _ (Iic (1 / 2)) (1 / 2 : ℝ) :=
        (hasDerivAt_exp_neg_inv_sq (by norm_num)).hasDerivWithinAt
      have hval : 2 * exp (-1 / (1 / 2 : ℝ) ^ 2) / (1 / 2 : ℝ) ^ 3 =
          16 * exp (-4) + 2 * (1 / 2 - 1 / 2) := by
        norm_num
        ring
      rw [hval] at hd
      exact hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hmem hev)
        (phi_eq_exp (by norm_num) le_rfl)
    have hR : HasDerivWithinAt phi _ (Ici (1 / 2)) (1 / 2) :=
      (hasDerivAt_quad (1 / 2)).hasDerivWithinAt.congr (fun _ ht => phi_eq_quad ht) (phi_eq_quad le_rfl)
    have hU := hL.union hR
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hU
    exact hU
  · rw [phiDeriv_eq_lin hgt.le]
    have hev : phi =ᶠ[𝓝 y] (fun t => exp (-4) + 16 * exp (-4) * (t - 1 / 2) + (t - 1 / 2) ^ 2) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      exact phi_eq_quad ht.le
    exact (hasDerivAt_quad y).congr_of_eventuallyEq hev

private lemma hasDerivAt_phi (y : ℝ) : HasDerivAt phi (phiDeriv y) y := by
  rcases lt_trichotomy y 0 with hneg | rfl | hpos
  · have h1 := hasDerivAt_phi_pos (neg_pos.mpr hneg)
    have h2 : HasDerivAt (fun t : ℝ => phi (-t)) _ y :=
      h1.comp y (hasDerivAt_neg y)
    have hfun : (fun t : ℝ => phi (-t)) = phi := funext phi_neg
    rw [hfun] at h2
    refine h2.congr_deriv ?_
    rw [phiDeriv_neg]
    ring
  · rw [phiDeriv_zero]; exact hasDerivAt_phi_zero
  · exact hasDerivAt_phi_pos hpos

private lemma continuous_phi : Continuous phi :=
  continuous_iff_continuousAt.mpr fun y => (hasDerivAt_phi y).continuousAt

private lemma continuousAt_phiDeriv_pos {y : ℝ} (hpos : 0 < y) : ContinuousAt phiDeriv y := by
  rcases lt_trichotomy y (1 / 2) with hlt | rfl | hgt
  · have hev : phiDeriv =ᶠ[𝓝 y] (fun t => 2 * exp (-1 / t ^ 2) / t ^ 3) := by
      filter_upwards [Ioo_mem_nhds hpos hlt] with t ht
      exact phiDeriv_eq_exp ht.1 ht.2.le
    have hcont : ContinuousAt (fun t : ℝ => 2 * exp (-1 / t ^ 2) / t ^ 3) y := by
      fun_prop (disch := positivity)
    exact hcont.congr hev.symm
  · have hL : ContinuousWithinAt phiDeriv (Iic (1 / 2)) (1 / 2) := by
      have hmem : Ioc (0 : ℝ) (1 / 2) ∈ 𝓝[≤] (1 / 2) := Ioc_mem_nhdsLE (by norm_num)
      have hcont : ContinuousAt (fun t : ℝ => 2 * exp (-1 / t ^ 2) / t ^ 3) (1 / 2) := by
        fun_prop (disch := norm_num)
      exact hcont.continuousWithinAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem hmem fun t ht => phiDeriv_eq_exp ht.1 ht.2)
        (phiDeriv_eq_exp (by norm_num) le_rfl)
    have hR : ContinuousWithinAt phiDeriv (Ici (1 / 2)) (1 / 2) := by
      have hcont : ContinuousAt (fun t : ℝ => 16 * exp (-4) + 2 * (t - 1 / 2)) (1 / 2) := by
        fun_prop
      exact hcont.continuousWithinAt.congr (fun t ht => phiDeriv_eq_lin ht) (phiDeriv_eq_lin le_rfl)
    exact continuousAt_iff_continuous_left_right.mpr ⟨hL, hR⟩
  · have hev : phiDeriv =ᶠ[𝓝 y] (fun t => 16 * exp (-4) + 2 * (t - 1 / 2)) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      exact phiDeriv_eq_lin ht.le
    exact (by fun_prop : ContinuousAt (fun t : ℝ => 16 * exp (-4) + 2 * (t - 1 / 2)) y).congr hev.symm

private lemma continuous_phiDeriv : Continuous phiDeriv := by
  rw [continuous_iff_continuousAt]
  intro y
  rcases lt_trichotomy y 0 with hneg | rfl | hpos
  · have hcomp : ContinuousAt (fun t : ℝ => -phiDeriv (-t)) y :=
      ((continuousAt_phiDeriv_pos (by linarith)).comp continuous_neg.continuousAt).neg
    have hfun : (fun t : ℝ => -phiDeriv (-t)) = phiDeriv := by
      ext t; rw [phiDeriv_neg, neg_neg]
    rwa [hfun] at hcomp
  · rw [ContinuousAt, phiDeriv_zero, Metric.tendsto_nhds]
    intro ε hε
    have hrad : 0 < min (1 / 2) (ε / 4) := lt_min (by norm_num) (by linarith)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hrad] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have ht1 : |t| < 1 / 2 := lt_of_lt_of_le ht (min_le_left _ _)
    have ht2 : |t| < ε / 4 := lt_of_lt_of_le ht (min_le_right _ _)
    rw [Real.dist_eq, sub_zero]
    by_cases h0 : t = 0
    · subst h0; simpa [phiDeriv_zero] using hε
    · have habs : 0 < |t| := abs_pos.mpr h0
      have hval : |phiDeriv t| = 2 * exp (-1 / |t| ^ 2) / |t| ^ 3 := by
        rcases lt_or_gt_of_ne h0 with hlt | hgt
        · have hnt : 0 < -t := by linarith
          have ht_neg : -t ≤ 1 / 2 := by linarith [abs_of_neg hlt]
          rw [abs_of_neg hlt, ← neg_neg t, phiDeriv_neg, abs_neg, neg_neg,
            phiDeriv_eq_exp hnt ht_neg]
          exact abs_of_pos (by positivity)
        · rw [abs_of_pos hgt, phiDeriv_eq_exp hgt (by linarith [abs_of_pos hgt])]
          exact abs_of_pos (by positivity)
      rw [hval]
      calc
        2 * exp (-1 / |t| ^ 2) / |t| ^ 3 ≤ 4 * |t| := exp_neg_inv_sq_div_cube_le habs
        _ < ε := by linarith
  · exact continuousAt_phiDeriv_pos hpos

private lemma strictMonoOn_phiDeriv_Icc : StrictMonoOn phiDeriv (Icc 0 (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) continuous_phiDeriv.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  have hx0 := hx.1
  have hx1 := hx.2
  have hev : phiDeriv =ᶠ[𝓝 x] (fun t => 2 * exp (-1 / t ^ 2) / t ^ 3) := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
    exact phiDeriv_eq_exp ht.1 ht.2.le
  have h1 :=
    (hasDerivAt_exp_neg_inv_sq hx0.ne').const_mul 2
  have h2 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
    have h := hasDerivAt_pow 3 x
    norm_num at h
    exact h
  have hd : HasDerivAt phiDeriv
      (2 * exp (-1 / x ^ 2) * (2 - 3 * x ^ 2) / x ^ 6) x := by
    have hdiv := h1.div h2 (pow_ne_zero 3 hx0.ne')
    refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
    field_simp
  rw [hd.deriv]
  have hpos : 0 < 2 - 3 * x ^ 2 := by nlinarith
  positivity

private lemma strictMono_phiDeriv : StrictMono phiDeriv := by
  have hpos : StrictMonoOn phiDeriv (Ici 0) := by
    intro a ha b hb hab
    by_cases ha1 : a ≤ 1 / 2
    · by_cases hb1 : b ≤ 1 / 2
      · exact strictMonoOn_phiDeriv_Icc ⟨ha, ha1⟩ ⟨hb, hb1⟩ hab
      · have hb1' := lt_of_not_ge hb1
        calc
          phiDeriv a ≤ phiDeriv (1 / 2) :=
            strictMonoOn_phiDeriv_Icc.monotoneOn ⟨ha, ha1⟩ ⟨by norm_num, le_rfl⟩ ha1
          _ < phiDeriv b := by
            rw [phiDeriv_eq_lin le_rfl, phiDeriv_eq_lin hb1'.le]
            linarith
    · have ha1' := le_of_not_ge ha1
      rw [phiDeriv_eq_lin ha1', phiDeriv_eq_lin (ha1'.trans hab.le)]
      linarith
  intro a b hab
  by_cases ha : 0 ≤ a
  · exact hpos ha (ha.trans hab.le) hab
  · have ha' := lt_of_not_ge ha
    by_cases hb : 0 ≤ b
    · have h0mem : (0 : ℝ) ∈ Ici 0 := mem_Ici.mpr le_rfl
      have h1 : phiDeriv a < 0 := by
        have := hpos h0mem (mem_Ici.mpr (by linarith : (0 : ℝ) ≤ -a)) (by linarith : (0 : ℝ) < -a)
        rw [phiDeriv_zero, phiDeriv_neg] at this
        linarith
      have h2 : 0 ≤ phiDeriv b := by
        rw [← phiDeriv_zero]
        exact hpos.monotoneOn h0mem (mem_Ici.mpr hb) hb
      linarith
    · have hb' := lt_of_not_ge hb
      have := hpos (mem_Ici.mpr (by linarith : (0 : ℝ) ≤ -b))
        (mem_Ici.mpr (by linarith : (0 : ℝ) ≤ -a)) (by linarith)
      rw [phiDeriv_neg, phiDeriv_neg] at this
      linarith

private lemma strictConvexOn_phi : StrictConvexOn ℝ Set.univ phi := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have hlt_case : ∀ u v c d : ℝ, u < v → 0 < c → 0 < d → c + d = 1 →
      phi (c * u + d * v) < c * phi u + d * phi v := by
    intro u v c d huv hc hd hcd
    set z := c * u + d * v
    have huz : u < z := by
      have : z - u = d * (v - u) := by linear_combination u * hcd
      nlinarith
    have hzv : z < v := by
      have : v - z = c * (v - u) := by linear_combination -v * hcd
      nlinarith
    obtain ⟨c₁, hc₁, hm₁⟩ := exists_hasDerivAt_eq_slope phi phiDeriv huz
      continuous_phi.continuousOn (fun t _ => hasDerivAt_phi t)
    obtain ⟨c₂, hc₂, hm₂⟩ := exists_hasDerivAt_eq_slope phi phiDeriv hzv
      continuous_phi.continuousOn (fun t _ => hasDerivAt_phi t)
    have hslope : (phi z - phi u) / (z - u) < (phi v - phi z) / (v - z) := by
      rw [← hm₁, ← hm₂]
      exact strictMono_phiDeriv (lt_trans hc₁.2 hc₂.1)
    have h1 :=
      (div_lt_div_iff₀ (sub_pos.mpr huz) (sub_pos.mpr hzv)).mp hslope
    have hzu_eq : z - u = d * (v - u) := by linear_combination u * hcd
    have hvz_eq : v - z = c * (v - u) := by linear_combination -v * hcd
    rw [hzu_eq, hvz_eq] at h1
    have h2 : (phi z - (c * phi u + d * phi v)) * (v - u) < 0 := by
      linear_combination h1 - phi z * (v - u) * hcd
    nlinarith [sub_pos.mpr huv]
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · simpa [smul_eq_mul] using hlt_case x y a b hlt ha hb hab
  · have := hlt_case y x b a hgt hb ha (by linarith)
    simpa [smul_eq_mul, add_comm] using this

private lemma strictMonoOn_phi_Ici : StrictMonoOn phi (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) continuous_phi.continuousOn ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [(hasDerivAt_phi x).deriv, ← phiDeriv_zero]
  exact strictMono_phiDeriv hx

private lemma phiDeriv_mul_pos {y : ℝ} (hy : y ≠ 0) : 0 < y * phiDeriv y := by
  rcases lt_or_gt_of_ne hy with h | h
  · have hd : phiDeriv y < 0 := by
      rw [← phiDeriv_zero]; exact strictMono_phiDeriv h
    exact mul_pos_of_neg_of_neg h hd
  · have hd : 0 < phiDeriv y := by
      rw [← phiDeriv_zero]; exact strictMono_phiDeriv h
    exact mul_pos h hd

private noncomputable def F (x y : ℝ) : ℝ := x ^ 2 + phi y

private lemma F_zero : F 0 0 = 0 := by
  simp [F, phi_zero]

private lemma F_neg (x y : ℝ) : F (-x) (-y) = F x y := by
  simp [F, phi_neg]

private lemma F_continuous : Continuous fun p : ℝ × ℝ => F p.1 p.2 :=
  (continuous_fst.pow 2).add (continuous_phi.comp continuous_snd)

private lemma F_strictConvex {x₁ y₁ x₂ y₂ a b : ℝ}
    (hne : (x₁, y₁) ≠ (x₂, y₂)) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    F (a * x₁ + b * x₂) (a * y₁ + b * y₂) < a * F x₁ y₁ + b * F x₂ y₂ := by
  have hdiff : a * x₁ ^ 2 + b * x₂ ^ 2 - (a * x₁ + b * x₂) ^ 2 = a * b * (x₁ - x₂) ^ 2 := by
    rw [show b = 1 - a by linarith]; ring
  unfold F
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ y₂ := fun h => hne (Prod.ext hx h)
    have hp := strictConvexOn_phi.2 (mem_univ y₁) (mem_univ y₂) hy ha hb hab
    simp only [smul_eq_mul] at hp
    simp [hx] at hdiff
    rw [hx]; linarith
  · have hp := strictConvexOn_phi.convexOn.2 (mem_univ y₁) (mem_univ y₂) ha.le hb.le hab
    simp only [smul_eq_mul] at hp
    linarith [mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))]

private lemma F_convex {x₁ y₁ x₂ y₂ a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    F (a * x₁ + b * x₂) (a * y₁ + b * y₂) ≤ a * F x₁ y₁ + b * F x₂ y₂ := by
  by_cases h1 : a = 0
  · subst h1; have : b = 1 := by linarith
    subst this; simp
  · by_cases h2 : b = 0
    · subst h2; have : a = 1 := by linarith
      subst this; simp
    · by_cases heq : (x₁, y₁) = (x₂, y₂)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hax : a * x₁ + b * x₁ = x₁ := by linear_combination x₁ * hab
        have hay : a * y₁ + b * y₁ = y₁ := by linear_combination y₁ * hab
        rw [hax, hay]
        linear_combination -(F x₁ y₁) * hab
      · exact (F_strictConvex heq (lt_of_le_of_ne ha (Ne.symm h1))
          (lt_of_le_of_ne hb (Ne.symm h2)) hab).le

private structure E2 where
  x : ℝ
  y : ℝ

private lemma E2.ext_iff {u v : E2} : u = v ↔ u.x = v.x ∧ u.y = v.y := by
  cases u; cases v; simp

private instance : AddCommGroup E2 where
  add u v := ⟨u.x + v.x, u.y + v.y⟩
  zero := ⟨0, 0⟩
  neg u := ⟨-u.x, -u.y⟩
  sub u v := ⟨u.x - v.x, u.y - v.y⟩
  nsmul n u := ⟨(n : ℝ) * u.x, (n : ℝ) * u.y⟩
  zsmul n u := ⟨(n : ℝ) * u.x, (n : ℝ) * u.y⟩
  add_assoc a b c := by apply E2.ext_iff.mpr; exact ⟨add_assoc _ _ _, add_assoc _ _ _⟩
  zero_add a := by apply E2.ext_iff.mpr; exact ⟨zero_add _, zero_add _⟩
  add_zero a := by apply E2.ext_iff.mpr; exact ⟨add_zero _, add_zero _⟩
  add_comm a b := by apply E2.ext_iff.mpr; exact ⟨add_comm _ _, add_comm _ _⟩
  neg_add_cancel a := by apply E2.ext_iff.mpr; exact ⟨neg_add_cancel _, neg_add_cancel _⟩
  sub_eq_add_neg a b := by apply E2.ext_iff.mpr; exact ⟨sub_eq_add_neg _ _, sub_eq_add_neg _ _⟩
  nsmul_zero a := by
    apply E2.ext_iff.mpr
    exact ⟨by change ((0 : ℕ) : ℝ) * a.x = 0; simp, by change ((0 : ℕ) : ℝ) * a.y = 0; simp⟩
  nsmul_succ n a := by
    apply E2.ext_iff.mpr
    exact ⟨by change ((n + 1 : ℕ) : ℝ) * a.x = (n : ℝ) * a.x + a.x; push_cast; ring,
      by change ((n + 1 : ℕ) : ℝ) * a.y = (n : ℝ) * a.y + a.y; push_cast; ring⟩
  zsmul_zero' a := by
    apply E2.ext_iff.mpr
    exact ⟨by change ((0 : ℤ) : ℝ) * a.x = 0; simp, by change ((0 : ℤ) : ℝ) * a.y = 0; simp⟩
  zsmul_succ' n a := by
    apply E2.ext_iff.mpr
    exact ⟨by
        change ((Int.ofNat n.succ : ℤ) : ℝ) * a.x = ((Int.ofNat n : ℤ) : ℝ) * a.x + a.x
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; push_cast; ring,
      by
        change ((Int.ofNat n.succ : ℤ) : ℝ) * a.y = ((Int.ofNat n : ℤ) : ℝ) * a.y + a.y
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; push_cast; ring⟩
  zsmul_neg' n a := by
    apply E2.ext_iff.mpr
    exact ⟨by
        change ((Int.negSucc n : ℤ) : ℝ) * a.x = -(((Int.ofNat n.succ : ℤ) : ℝ) * a.x)
        rw [Int.ofNat_eq_natCast]; push_cast; ring,
      by
        change ((Int.negSucc n : ℤ) : ℝ) * a.y = -(((Int.ofNat n.succ : ℤ) : ℝ) * a.y)
        rw [Int.ofNat_eq_natCast]; push_cast; ring⟩

private instance : Module ℝ E2 where
  smul c u := ⟨c * u.x, c * u.y⟩
  one_smul u := by apply E2.ext_iff.mpr; exact ⟨one_mul _, one_mul _⟩
  mul_smul c d u := by apply E2.ext_iff.mpr; exact ⟨mul_assoc _ _ _, mul_assoc _ _ _⟩
  smul_zero c := by apply E2.ext_iff.mpr; exact ⟨mul_zero _, mul_zero _⟩
  smul_add c u v := by apply E2.ext_iff.mpr; exact ⟨mul_add _ _ _, mul_add _ _ _⟩
  add_smul c d u := by apply E2.ext_iff.mpr; exact ⟨add_mul _ _ _, add_mul _ _ _⟩
  zero_smul u := by apply E2.ext_iff.mpr; exact ⟨zero_mul _, zero_mul _⟩

private noncomputable def luxSet (v : E2) : Set ℝ :=
  { r : ℝ | 0 < r ∧ F (v.x / r) (v.y / r) ≤ 1 }

private noncomputable def luxNorm (v : E2) : ℝ :=
  sInf (luxSet v)

private lemma luxSet_nonempty (v : E2) : (luxSet v).Nonempty := by
  let R : ℝ := max (2 * |v.x|) (max (4 * |v.y|) 1)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨R, hR, ?_⟩
  have hx : |v.x / R| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]
    have : 2 * |v.x| ≤ R := le_max_left _ _
    linarith
  have hy : |v.y / R| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]
    have : 4 * |v.y| ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have hx2 : (v.x / R) ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_abs (v.x / R), abs_nonneg (v.x / R)]
  have hy2 : phi (v.y / R) ≤ 1 / 16 := by
    by_cases h0 : v.y / R = 0
    · rw [h0, phi_zero]; norm_num
    · have habs := abs_pos.mpr h0
      have hle : |v.y / R| ≤ 1 / 2 := by linarith
      have hphi : phi (v.y / R) = exp (-1 / |v.y / R| ^ 2) := by
        simpa [phi] using phi_eq_exp habs hle
      rw [hphi]
      calc
        exp (-1 / |v.y / R| ^ 2) ≤ |v.y / R| ^ 2 := exp_neg_inv_sq_le_sq habs
        _ ≤ (1 / 4) ^ 2 := by nlinarith
        _ = 1 / 16 := by norm_num
  unfold F; linarith

private lemma luxSet_bddBelow (v : E2) : BddBelow (luxSet v) :=
  ⟨0, fun _ hr => hr.1.le⟩

private lemma luxNorm_nonneg (v : E2) : 0 ≤ luxNorm v :=
  Real.sInf_nonneg fun _ hr => hr.1.le

private lemma luxNorm_zero : luxNorm 0 = 0 := by
  refine le_antisymm ?_ (luxNorm_nonneg 0)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  refine csInf_le (luxSet_bddBelow 0) ⟨hε, ?_⟩
  show F ((0 : ℝ) / ε) ((0 : ℝ) / ε) ≤ 1
  simp [F_zero]

private lemma luxNorm_pos_of_ne_zero {v : E2} (hv : v ≠ 0) : 0 < luxNorm v := by
  have hrad : ∃ c > 0, ∀ r ∈ luxSet v, c ≤ r := by
    by_cases hx : v.x ≠ 0
    · refine ⟨|v.x|, abs_pos.mpr hx, fun r hr => ?_⟩
      have h1 : (v.x / r) ^ 2 ≤ 1 := by
        have := hr.2; unfold F at this; linarith [phi_nonneg (v.y / r)]
      have h2 : |v.x / r| ≤ 1 := by nlinarith [sq_abs (v.x / r)]
      rw [abs_div, abs_of_pos hr.1, div_le_one hr.1] at h2
      exact h2
    · push Not at hx
      have hy : v.y ≠ 0 := fun h => hv (E2.ext_iff.mpr ⟨hx, h⟩)
      refine ⟨|v.y| / 2, by positivity, fun r hr => ?_⟩
      have h1 : phi (v.y / r) ≤ 1 := by
        have := hr.2; unfold F at this; linarith [sq_nonneg (v.x / r)]
      have h2 : |v.y / r| ≤ 2 := by
        by_contra hgt
        push Not at hgt
        have hphi := phi_eq_quad (y := |v.y / r|) (by linarith)
        have hge : 1 < phi |v.y / r| := by
          rw [hphi]
          have : 0 < exp (-4) := exp_pos _
          nlinarith
        have : phi (v.y / r) = phi |v.y / r| := by simp [phi]
        linarith
      rw [abs_div, abs_of_pos hr.1, div_le_iff₀ hr.1] at h2
      linarith
  rcases hrad with ⟨c, hc, hle⟩
  exact lt_of_lt_of_le hc (le_csInf (luxSet_nonempty v) hle)

private lemma F_strictAnti_div {v : E2} (hv : v ≠ 0) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h : r₁ < r₂) :
    F (v.x / r₂) (v.y / r₂) < F (v.x / r₁) (v.y / r₁) := by
  have hr₂ := hr₁.trans h
  have hx_le : (v.x / r₂) ^ 2 ≤ (v.x / r₁) ^ 2 := by
    have : |v.x / r₂| ≤ |v.x / r₁| := by
      rw [abs_div, abs_div, abs_of_pos hr₁, abs_of_pos hr₂]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hr₁ h.le
    nlinarith [sq_abs (v.x / r₂), sq_abs (v.x / r₁), abs_nonneg (v.x / r₂)]
  have hy_le : phi (v.y / r₂) ≤ phi (v.y / r₁) := by
    have h1 : |v.y / r₂| ≤ |v.y / r₁| := by
      rw [abs_div, abs_div, abs_of_pos hr₁, abs_of_pos hr₂]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hr₁ h.le
    have := strictMonoOn_phi_Ici.monotoneOn (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (abs_nonneg _)) h1
    simpa [phi] using this
  by_cases hx : v.x ≠ 0
  · have hlt : |v.x / r₂| < |v.x / r₁| := by
      rw [abs_div, abs_div, abs_of_pos hr₁, abs_of_pos hr₂]
      exact div_lt_div_of_pos_left (abs_pos.mpr hx) hr₁ h
    have hx_lt : (v.x / r₂) ^ 2 < (v.x / r₁) ^ 2 := by
      nlinarith [sq_abs (v.x / r₂), sq_abs (v.x / r₁), abs_nonneg (v.x / r₂)]
    unfold F; linarith
  · push Not at hx
    have hy : v.y ≠ 0 := fun h0 => hv (E2.ext_iff.mpr ⟨hx, h0⟩)
    have hlt : |v.y / r₂| < |v.y / r₁| := by
      rw [abs_div, abs_div, abs_of_pos hr₁, abs_of_pos hr₂]
      exact div_lt_div_of_pos_left (abs_pos.mpr hy) hr₁ h
    have hy_lt : phi (v.y / r₂) < phi (v.y / r₁) := by
      have := strictMonoOn_phi_Ici (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (abs_nonneg _)) hlt
      simpa [phi] using this
    unfold F; linarith

private lemma F_div_luxNorm_eq_one {v : E2} (hv : v ≠ 0) :
    F (v.x / luxNorm v) (v.y / luxNorm v) = 1 := by
  set r := luxNorm v
  have hr : 0 < r := luxNorm_pos_of_ne_zero hv
  have hcont : ContinuousAt (fun t : ℝ => F (v.x / t) (v.y / t)) r := by
    have h1 : ContinuousAt (fun t : ℝ => (v.x / t, v.y / t)) r :=
      (continuousAt_const.div continuousAt_id hr.ne').prodMk
        (continuousAt_const.div continuousAt_id hr.ne')
    exact F_continuous.continuousAt.comp h1
  have hle : F (v.x / r) (v.y / r) ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hev : ∀ᶠ t in 𝓝 r, 1 < F (v.x / t) (v.y / t) :=
      hcont.eventually (Ioi_mem_nhds hgt)
    rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
    obtain ⟨t, ht, htr⟩ := lt_sInf_add_pos (luxSet_nonempty v) hδ
    have htr' : t < r + δ := htr
    have hge : r ≤ t := csInf_le (luxSet_bddBelow v) ht
    have hdist : dist t r < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
      linarith
    linarith [hball hdist, ht.2]
  have hge : 1 ≤ F (v.x / r) (v.y / r) := by
    by_contra hlt
    push Not at hlt
    have hev : ∀ᶠ t in 𝓝 r, F (v.x / t) (v.y / t) < 1 :=
      hcont.eventually (Iio_mem_nhds hlt)
    rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
    let t := r - min (r / 2) (δ / 2)
    have htpos : 0 < t := by
      have : min (r / 2) (δ / 2) ≤ r / 2 := min_le_left _ _
      linarith
    have hdist : dist t r < δ := by
      rw [Real.dist_eq]
      have h1 : 0 < min (r / 2) (δ / 2) := lt_min (by linarith) (by linarith)
      have h2 : min (r / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
      rw [show t - r = -min (r / 2) (δ / 2) by ring, abs_neg, abs_of_pos h1]
      linarith
    have hmem : t ∈ luxSet v := ⟨htpos, (hball hdist).le⟩
    have hle' : r ≤ t := csInf_le (luxSet_bddBelow v) hmem
    have : 0 < min (r / 2) (δ / 2) := lt_min (by linarith) (by linarith)
    linarith
  exact le_antisymm hle hge

private lemma luxNorm_le_iff {v : E2} {r : ℝ} (hr : 0 < r) :
    luxNorm v ≤ r ↔ F (v.x / r) (v.y / r) ≤ 1 := by
  constructor
  · intro hle
    by_cases hv : v = 0
    · subst hv; show F ((0 : ℝ) / r) ((0 : ℝ) / r) ≤ 1; simp [F_zero]
    · have hpos := luxNorm_pos_of_ne_zero hv
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [← heq, F_div_luxNorm_eq_one hv]
      · exact (F_strictAnti_div hv hpos hlt).le.trans (F_div_luxNorm_eq_one hv).le
  · intro hF
    exact csInf_le (luxSet_bddBelow v) ⟨hr, hF⟩

private lemma luxNorm_eq_one_iff {v : E2} : luxNorm v = 1 ↔ F v.x v.y = 1 := by
  constructor
  · intro h1
    have hv : v ≠ 0 := by intro h0; subst h0; rw [luxNorm_zero] at h1; norm_num at h1
    have := F_div_luxNorm_eq_one hv
    simpa [h1] using this
  · intro hF
    have hv : v ≠ 0 := by
      intro h0; subst h0
      have h0' : F 0 0 = 1 := hF
      rw [F_zero] at h0'; norm_num at h0'
    have hpos := luxNorm_pos_of_ne_zero hv
    have h1 := F_div_luxNorm_eq_one hv
    rcases lt_trichotomy (luxNorm v) 1 with hlt | heq | hgt
    · have := F_strictAnti_div hv hpos hlt
      simp [h1, hF] at this
    · exact heq
    · have := F_strictAnti_div hv zero_lt_one hgt
      simp [h1, hF] at this

private lemma luxNorm_smul (c : ℝ) (v : E2) : luxNorm (c • v) = |c| * luxNorm v := by
  by_cases hc : c = 0
  · subst hc; simp [luxNorm_zero]
  · by_cases hv : v = 0
    · subst hv; simp [luxNorm_zero]
    · have hcv : c • v ≠ 0 := fun h => by
        have hx : c * v.x = 0 := congrArg E2.x h
        have hy : c * v.y = 0 := congrArg E2.y h
        exact hv (E2.ext_iff.mpr ⟨(mul_eq_zero.mp hx).resolve_left hc,
          (mul_eq_zero.mp hy).resolve_left hc⟩)
      have hr : 0 < |c| * luxNorm v := mul_pos (abs_pos.mpr hc) (luxNorm_pos_of_ne_zero hv)
      have hF : F ((c • v).x / (|c| * luxNorm v)) ((c • v).y / (|c| * luxNorm v)) = 1 := by
        rcases lt_or_gt_of_ne hc with hneg | hpos
        · rw [abs_of_neg hneg]
          have hx : (c • v).x / (-c * luxNorm v) = -(v.x / luxNorm v) := by
            change c * v.x / (-c * luxNorm v) = -(v.x / luxNorm v)
            field_simp [hc]
          have hy : (c • v).y / (-c * luxNorm v) = -(v.y / luxNorm v) := by
            change c * v.y / (-c * luxNorm v) = -(v.y / luxNorm v)
            field_simp [hc]
          rw [hx, hy, F_neg, F_div_luxNorm_eq_one hv]
        · rw [abs_of_pos hpos]
          have hx : (c • v).x / (c * luxNorm v) = v.x / luxNorm v := by
            change c * v.x / (c * luxNorm v) = v.x / luxNorm v
            field_simp [hc]
          have hy : (c • v).y / (c * luxNorm v) = v.y / luxNorm v := by
            change c * v.y / (c * luxNorm v) = v.y / luxNorm v
            field_simp [hc]
          rw [hx, hy, F_div_luxNorm_eq_one hv]
      have h1 := F_div_luxNorm_eq_one hcv
      have hpos' := luxNorm_pos_of_ne_zero hcv
      rcases lt_trichotomy (luxNorm (c • v)) (|c| * luxNorm v) with hlt | heq | hgt
      · linarith [F_strictAnti_div hcv hpos' hlt]
      · exact heq
      · linarith [F_strictAnti_div hcv hr hgt]

private lemma luxNorm_add_le (u v : E2) : luxNorm (u + v) ≤ luxNorm u + luxNorm v := by
  by_cases hu : u = 0
  · subst hu; simp [luxNorm_zero]
  · by_cases hv : v = 0
    · subst hv; simp [luxNorm_zero]
    · set a := luxNorm u
      set b := luxNorm v
      have ha : 0 < a := luxNorm_pos_of_ne_zero hu
      have hb : 0 < b := luxNorm_pos_of_ne_zero hv
      have hab : 0 < a + b := by linarith
      rw [luxNorm_le_iff hab]
      have hx : (u + v).x / (a + b) = (a / (a + b)) * (u.x / a) + (b / (a + b)) * (v.x / b) := by
        change (u.x + v.x) / (a + b) = _
        field_simp [ha.ne', hb.ne', hab.ne']
      have hy : (u + v).y / (a + b) = (a / (a + b)) * (u.y / a) + (b / (a + b)) * (v.y / b) := by
        change (u.y + v.y) / (a + b) = _
        field_simp [ha.ne', hb.ne', hab.ne']
      rw [hx, hy]
      have hconv := F_convex (x₁ := u.x / a) (y₁ := u.y / a) (x₂ := v.x / b) (y₂ := v.y / b)
        (a := a / (a + b)) (b := b / (a + b)) (by positivity) (by positivity)
        (by field_simp [hab.ne'])
      rw [F_div_luxNorm_eq_one hu, F_div_luxNorm_eq_one hv] at hconv
      calc
        F (a / (a + b) * (u.x / a) + b / (a + b) * (v.x / b))
            (a / (a + b) * (u.y / a) + b / (a + b) * (v.y / b))
            ≤ a / (a + b) * 1 + b / (a + b) * 1 := hconv
        _ = 1 := by field_simp [hab.ne']

private noncomputable instance : NormedAddCommGroup E2 where
  norm := luxNorm
  dist u v := luxNorm (u - v)
  dist_self u := by rw [sub_self, luxNorm_zero]
  dist_comm u v := by
    have h : u - v = (-1 : ℝ) • (v - u) := by
      apply E2.ext_iff.mpr
      exact ⟨by change u.x - v.x = -1 * (v.x - u.x); ring,
        by change u.y - v.y = -1 * (v.y - u.y); ring⟩
    rw [h, luxNorm_smul]
    norm_num
  dist_triangle u v w := by
    have h : u - w = (u - v) + (v - w) := by abel
    rw [h]
    exact luxNorm_add_le _ _
  eq_of_dist_eq_zero h := by
    by_contra hne
    exact (luxNorm_pos_of_ne_zero (sub_ne_zero.mpr hne)).ne' h
  dist_eq u v := by
    have h : u - v = (-1 : ℝ) • (-u + v) := by
      apply E2.ext_iff.mpr
      exact ⟨by change u.x - v.x = -1 * (-u.x + v.x); ring,
        by change u.y - v.y = -1 * (-u.y + v.y); ring⟩
    rw [h, luxNorm_smul]
    norm_num

private noncomputable instance : NormedSpace ℝ E2 :=
  ⟨fun c v => by
    change luxNorm (c • v) ≤ ‖c‖ * luxNorm v
    rw [norm_eq_abs, luxNorm_smul]⟩

private lemma e2_norm_def (v : E2) : ‖v‖ = luxNorm v := rfl

private def e2Equiv : E2 ≃ₗ[ℝ] ℝ × ℝ where
  toFun v := (v.x, v.y)
  invFun p := ⟨p.1, p.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private instance : FiniteDimensional ℝ E2 :=
  Module.Finite.equiv e2Equiv.symm

private lemma continuous_e2_x : Continuous (fun v : E2 => v.x) :=
  continuous_fst.comp (e2Equiv.toLinearMap.continuous_of_finiteDimensional)

private lemma continuous_e2_y : Continuous (fun v : E2 => v.y) :=
  continuous_snd.comp (e2Equiv.toLinearMap.continuous_of_finiteDimensional)

private lemma uniformConvex_E2 : UniformConvexSpace E2 := by
  refine ⟨fun ε hε => ?_⟩
  let S : Set E2 := Metric.sphere (0 : E2) 1
  let K : Set (E2 × E2) := (S ×ˢ S) ∩ { p : E2 × E2 | ε ≤ ‖p.1 - p.2‖ }
  have hS : IsCompact S := isCompact_sphere (0 : E2) 1
  have hK : IsCompact K := by
    refine (hS.prod hS).inter_right ?_
    exact isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm
  by_cases hne : K.Nonempty
  · have hcont : ContinuousOn (fun p : E2 × E2 => 2 - ‖p.1 + p.2‖) K :=
      (continuous_const.sub (continuous_fst.add continuous_snd).norm).continuousOn
    obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne hcont
    have hp1 : ‖p₀.1‖ = 1 := by simpa [S, Metric.mem_sphere] using hp₀.1.1
    have hp2 : ‖p₀.2‖ = 1 := by simpa [S, Metric.mem_sphere] using hp₀.1.2
    have hne12 : p₀.1 ≠ p₀.2 := by
      intro heq
      have hdist : ε ≤ ‖p₀.1 - p₀.2‖ := hp₀.2
      rw [heq, sub_self, norm_zero] at hdist
      linarith
    have hF1 : F p₀.1.x p₀.1.y = 1 := luxNorm_eq_one_iff.mp hp1
    have hF2 : F p₀.2.x p₀.2.y = 1 := luxNorm_eq_one_iff.mp hp2
    have hprod_ne : (p₀.1.x, p₀.1.y) ≠ (p₀.2.x, p₀.2.y) := fun h =>
      hne12 (E2.ext_iff.mpr (Prod.mk.inj h))
    have hFmid : F ((p₀.1 + p₀.2).x / 2) ((p₀.1 + p₀.2).y / 2) < 1 := by
      have h := F_strictConvex hprod_ne (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) (by norm_num)
      rw [hF1, hF2] at h
      have hx : (p₀.1 + p₀.2).x / 2 = 1 / 2 * p₀.1.x + 1 / 2 * p₀.2.x := by
        change (p₀.1.x + p₀.2.x) / 2 = _; ring
      have hy : (p₀.1 + p₀.2).y / 2 = 1 / 2 * p₀.1.y + 1 / 2 * p₀.2.y := by
        change (p₀.1.y + p₀.2.y) / 2 = _; ring
      rw [hx, hy]; linarith
    have hnorm_lt : ‖p₀.1 + p₀.2‖ < 2 := by
      rw [e2_norm_def]
      by_cases hsum : p₀.1 + p₀.2 = 0
      · rw [hsum, luxNorm_zero]; norm_num
      · have h1 := F_div_luxNorm_eq_one hsum
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with heq | hlt
        · rw [← heq] at h1; linarith
        · linarith [F_strictAnti_div hsum (by norm_num : (0 : ℝ) < 2) hlt]
    refine ⟨2 - ‖p₀.1 + p₀.2‖, by linarith, fun u hu v hv huv => ?_⟩
    have hmem : (u, v) ∈ K := ⟨⟨by simpa [S, Metric.mem_sphere] using hu,
      by simpa [S, Metric.mem_sphere] using hv⟩, huv⟩
    have hle : 2 - ‖p₀.1 + p₀.2‖ ≤ 2 - ‖u + v‖ := isMinOn_iff.mp hmin (u, v) hmem
    linarith
  · refine ⟨1, zero_lt_one, fun u hu v hv huv => ?_⟩
    exfalso
    exact hne ⟨(u, v), ⟨⟨by simpa [S, Metric.mem_sphere] using hu,
      by simpa [S, Metric.mem_sphere] using hv⟩, huv⟩⟩

private noncomputable def ip (u v : E2) : ℝ := u.x * v.x + u.y * v.y

private noncomputable def gradF (u : E2) : E2 := ⟨2 * u.x, phiDeriv u.y⟩

private lemma hasDerivAt_F_line (u h : E2) (s : ℝ) :
    HasDerivAt (fun t : ℝ => F (u.x + t * h.x) (u.y + t * h.y))
      (ip (gradF (u + s • h)) h) s := by
  have hx : HasDerivAt (fun t : ℝ => u.x + t * h.x) h.x s := by
    refine ((hasDerivAt_const s u.x).add ((hasDerivAt_id s).mul_const h.x)).congr_deriv ?_
    ring
  have hy : HasDerivAt (fun t : ℝ => u.y + t * h.y) h.y s := by
    refine ((hasDerivAt_const s u.y).add ((hasDerivAt_id s).mul_const h.y)).congr_deriv ?_
    ring
  have h1 : HasDerivAt (fun t : ℝ => (u.x + t * h.x) ^ 2) (2 * (u.x + s * h.x) * h.x) s := by
    have hd := hx.pow 2
    norm_num at hd
    exact hd
  have h2 : HasDerivAt (phi ∘ fun t : ℝ => u.y + t * h.y) (phiDeriv (u.y + s * h.y) * h.y) s :=
    (hasDerivAt_phi (u.y + s * h.y)).comp s hy
  exact h1.add h2

private lemma e2_coord_le (v : E2) : |v.x| ≤ ‖v‖ ∧ |v.y| ≤ 2 * ‖v‖ := by
  rw [e2_norm_def]
  by_cases hv : v = 0
  · subst hv
    change |(0 : ℝ)| ≤ luxNorm 0 ∧ |(0 : ℝ)| ≤ 2 * luxNorm 0
    simp [luxNorm_zero]
  · have hpos := luxNorm_pos_of_ne_zero hv
    have h1 := F_div_luxNorm_eq_one hv
    have hx1 : (v.x / luxNorm v) ^ 2 ≤ 1 := by
      unfold F at h1; linarith [phi_nonneg (v.y / luxNorm v)]
    have hx2 : |v.x| ≤ luxNorm v := by
      have : |v.x / luxNorm v| ≤ 1 := by nlinarith [sq_abs (v.x / luxNorm v)]
      rwa [abs_div, abs_of_pos hpos, div_le_one hpos] at this
    have hy1 : phi (v.y / luxNorm v) ≤ 1 := by
      unfold F at h1; linarith [sq_nonneg (v.x / luxNorm v)]
    have hy2 : |v.y| ≤ 2 * luxNorm v := by
      have hle2 : |v.y / luxNorm v| ≤ 2 := by
        by_contra hgt
        push Not at hgt
        have hphi : phi |v.y / luxNorm v| = exp (-4) +
            16 * exp (-4) * (|v.y / luxNorm v| - 1 / 2) + (|v.y / luxNorm v| - 1 / 2) ^ 2 :=
          phi_eq_quad (by linarith)
        have : phi (v.y / luxNorm v) = phi |v.y / luxNorm v| := by simp [phi]
        nlinarith [exp_pos (-4)]
      rwa [abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hle2
    exact ⟨hx2, hy2⟩

private lemma uniformlySmooth_step {ε c₀ B ρ t : ℝ} (hε : 0 < ε) (hc₀ : 0 < c₀) (hB : 0 < B)
    (hρ : 0 < ρ) (ht0 : 0 < t)
    (huc_ρ : ∀ x ∈ Metric.closedBall (0 : E2) 3, ∀ y ∈ Metric.closedBall (0 : E2) 3,
      dist x y < ρ → dist (2 * x.x, phiDeriv x.y) (2 * y.x, phiDeriv y.y) <
        ε * c₀ / (6 * (2 * (1 + B / c₀ + ε))))
    (ht1 : t ≤ 1 / (2 * (B / c₀ + ε)))
    (ht2 : t ≤ 1 / (2 * (1 + B / c₀ + ε)))
    (ht3 : t ≤ ρ / (2 * (2 * (1 + B / c₀ + ε))))
    {u w : E2} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hdu : c₀ ≤ ip (gradF u) u) (hnum_le : |ip (gradF u) w| ≤ B) :
    ‖u + t • w‖ ≤ 1 + (ip (gradF u) w / ip (gradF u) u + ε) * t := by
  set M := 2 * (1 + B / c₀ + ε)
  have hM : 0 < M := by positivity
  have hdu_pos := lt_of_lt_of_le hc₀ hdu
  set a := ip (gradF u) w / ip (gradF u) u
  have ha_le : |a| ≤ B / c₀ := by
    rw [abs_div, abs_of_pos hdu_pos]
    exact div_le_div₀ hB.le hnum_le hc₀ hdu
  have haε : |a + ε| ≤ B / c₀ + ε := by
    calc |a + ε| ≤ |a| + |ε| := abs_add_le a ε
      _ = |a| + ε := by rw [abs_of_pos hε]
      _ ≤ B / c₀ + ε := by linarith
  set r := 1 + (a + ε) * t
  have htr1 : |(a + ε) * t| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos ht0]
    have hpos : 0 < B / c₀ + ε := by positivity
    calc |a + ε| * t ≤ (B / c₀ + ε) * (1 / (2 * (B / c₀ + ε))) :=
          mul_le_mul haε ht1 ht0.le hpos.le
      _ = 1 / 2 := by field_simp [hpos.ne']
  have hr_lo : 1 / 2 ≤ r := by linarith [(abs_le.mp htr1).1]
  have hr_hi : r ≤ 2 := by linarith [(abs_le.mp htr1).2]
  have hr_pos : 0 < r := by linarith
  rw [e2_norm_def, luxNorm_le_iff hr_pos]
  let h : E2 := r⁻¹ • (t • w - ((a + ε) * t) • u)
  have hnorm_h : ‖h‖ ≤ M * t := by
    have h1 : ‖t • w - ((a + ε) * t) • u‖ ≤ (1 + B / c₀ + ε) * t := by
      calc ‖t • w - ((a + ε) * t) • u‖ ≤ ‖t • w‖ + ‖((a + ε) * t) • u‖ := norm_sub_le _ _
        _ = |t| * ‖w‖ + |(a + ε) * t| * ‖u‖ := by
          rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs]
        _ = t + |a + ε| * t := by
          rw [hw, hu, mul_one, mul_one, abs_of_pos ht0, abs_mul, abs_of_pos ht0]
        _ ≤ t + (B / c₀ + ε) * t := by nlinarith
        _ = (1 + B / c₀ + ε) * t := by ring
    have hinv : r⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hr_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    calc ‖h‖ = r⁻¹ * ‖t • w - ((a + ε) * t) • u‖ := by
          rw [norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
      _ ≤ 2 * ((1 + B / c₀ + ε) * t) := mul_le_mul hinv h1 (norm_nonneg _) (by norm_num)
      _ = M * t := by simp only [M]; ring
  have hshift_x : (u + t • w).x / r = u.x + h.x := by
    change (u.x + t * w.x) / r = u.x + r⁻¹ * (t * w.x - (a + ε) * t * u.x)
    have hr_def : r = 1 + (a + ε) * t := rfl
    field_simp [hr_pos.ne']
    linarith
  have hshift_y : (u + t • w).y / r = u.y + h.y := by
    change (u.y + t * w.y) / r = u.y + r⁻¹ * (t * w.y - (a + ε) * t * u.y)
    have hr_def : r = 1 + (a + ε) * t := rfl
    field_simp [hr_pos.ne']
    linarith
  rw [hshift_x, hshift_y]
  let g : ℝ → ℝ := fun s => F (u.x + s * h.x) (u.y + s * h.y)
  obtain ⟨θ, hθ, hmvt⟩ := exists_hasDerivAt_eq_slope g (fun s => ip (gradF (u + s • h)) h)
    zero_lt_one (fun s _ => (hasDerivAt_F_line u h s).continuousAt.continuousWithinAt)
    (fun s _ => hasDerivAt_F_line u h s)
  have hg0 : g 0 = 1 := by
    show F (u.x + 0 * h.x) (u.y + 0 * h.y) = 1
    simpa using luxNorm_eq_one_iff.mp hu
  have hg1 : g 1 = F (u.x + h.x) (u.y + h.y) := by
    show F (u.x + 1 * h.x) (u.y + 1 * h.y) = _; simp
  have hFdiff : F (u.x + h.x) (u.y + h.y) - 1 = ip (gradF (u + θ • h)) h := by
    have h0 : g 1 - g 0 = ip (gradF (u + θ • h)) h := by simpa using hmvt.symm
    rwa [hg1, hg0] at h0
  have hmain : ip (gradF u) h = -(ε * t / r) * ip (gradF u) u := by
    have ha_eq : a * (2 * u.x * u.x + phiDeriv u.y * u.y) =
        2 * u.x * w.x + phiDeriv u.y * w.y :=
      div_mul_cancel₀ _ hdu_pos.ne'
    have h1 : 2 * u.x * (t * w.x - (a + ε) * t * u.x) +
        phiDeriv u.y * (t * w.y - (a + ε) * t * u.y) =
      -(ε * t) * (2 * u.x * u.x + phiDeriv u.y * u.y) := by
      linear_combination -t * ha_eq
    calc
      ip (gradF u) h = r⁻¹ * (2 * u.x * (t * w.x - (a + ε) * t * u.x) +
          phiDeriv u.y * (t * w.y - (a + ε) * t * u.y)) := by
        change 2 * u.x * (r⁻¹ * (t * w.x - (a + ε) * t * u.x)) +
          phiDeriv u.y * (r⁻¹ * (t * w.y - (a + ε) * t * u.y)) = _
        ring
      _ = r⁻¹ * (-(ε * t) * (2 * u.x * u.x + phiDeriv u.y * u.y)) := by rw [h1]
      _ = -(ε * t / r) * ip (gradF u) u := by unfold ip gradF; ring
  have hmain_le : ip (gradF u) h ≤ -(ε * c₀ / 2) * t := by
    rw [hmain]
    have h1 : ε * t / 2 ≤ ε * t / r := div_le_div_of_nonneg_left (by positivity) hr_pos hr_hi
    have h2 : (ε * t / 2) * c₀ ≤ (ε * t / r) * ip (gradF u) u :=
      mul_le_mul h1 hdu hc₀.le (by positivity)
    linarith
  have hMt1 : M * t ≤ 1 := by
    calc M * t ≤ M * (1 / M) := mul_le_mul_of_nonneg_left ht2 hM.le
      _ = 1 := by field_simp [hM.ne']
  have hMtρ : M * t < ρ := by
    calc M * t ≤ M * (ρ / (2 * M)) := mul_le_mul_of_nonneg_left ht3 hM.le
      _ = ρ / 2 := by field_simp [hM.ne']
      _ < ρ := by linarith
  have hu_ball : u ∈ Metric.closedBall (0 : E2) 3 := by
    rw [Metric.mem_closedBall, dist_zero_right, hu]; norm_num
  have hθ_ball : u + θ • h ∈ Metric.closedBall (0 : E2) 3 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := mul_le_mul hθ.2.le hnorm_h (norm_nonneg _) zero_le_one
    calc ‖u + θ • h‖ ≤ ‖u‖ + ‖θ • h‖ := norm_add_le _ _
      _ = 1 + θ * ‖h‖ := by rw [hu, norm_smul, norm_eq_abs, abs_of_pos hθ.1]
      _ ≤ 3 := by linarith
  have hdist_θ : dist (u + θ • h) u < ρ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_abs, abs_of_pos hθ.1]
    calc θ * ‖h‖ ≤ 1 * (M * t) := mul_le_mul hθ.2.le hnorm_h (norm_nonneg _) zero_le_one
      _ = M * t := one_mul _
      _ < ρ := hMtρ
  have hgrad_close := huc_ρ (u + θ • h) hθ_ball u hu_ball hdist_θ
  rw [Prod.dist_eq, max_lt_iff] at hgrad_close
  have hdx : |2 * (u + θ • h).x - 2 * u.x| < ε * c₀ / (6 * M) := by
    simpa [Real.dist_eq] using hgrad_close.1
  have hdy : |phiDeriv (u + θ • h).y - phiDeriv u.y| < ε * c₀ / (6 * M) := by
    simpa [Real.dist_eq] using hgrad_close.2
  have herr_le : |ip (gradF (u + θ • h)) h - ip (gradF u) h| ≤ (ε * c₀ / 2) * t := by
    have heq : ip (gradF (u + θ • h)) h - ip (gradF u) h =
        (2 * (u + θ • h).x - 2 * u.x) * h.x +
          (phiDeriv (u + θ • h).y - phiDeriv u.y) * h.y := by
      unfold ip gradF; ring
    rw [heq]
    have hx_le := le_trans (e2_coord_le h).1 hnorm_h
    have hy_le : |h.y| ≤ 2 * (M * t) := le_trans (e2_coord_le h).2 (by linarith)
    calc
      |(2 * (u + θ • h).x - 2 * u.x) * h.x + (phiDeriv (u + θ • h).y - phiDeriv u.y) * h.y|
          ≤ |2 * (u + θ • h).x - 2 * u.x| * |h.x| +
              |phiDeriv (u + θ • h).y - phiDeriv u.y| * |h.y| := by
        simpa [abs_mul] using abs_add_le
          ((2 * (u + θ • h).x - 2 * u.x) * h.x) ((phiDeriv (u + θ • h).y - phiDeriv u.y) * h.y)
      _ ≤ (ε * c₀ / (6 * M)) * (M * t) + (ε * c₀ / (6 * M)) * (2 * (M * t)) := by gcongr
      _ = (ε * c₀ / 2) * t := by field_simp [hM.ne']; ring
  linarith [(abs_le.mp herr_le).2]

private lemma uniformlySmooth_E2 : OMA.S_mo_296883.IsUniformlySmooth E2 := by
  intro ε hε
  let S : Set E2 := Metric.sphere (0 : E2) 1
  have hS := isCompact_sphere (0 : E2) 1
  have hSne : S.Nonempty := ⟨⟨1, 0⟩, by
    rw [Metric.mem_sphere, dist_zero_right, e2_norm_def]
    exact luxNorm_eq_one_iff.mpr (by simp [F, phi_zero])⟩
  have hgrad_cont : Continuous gradF := by
    have h1 : Continuous (fun u : E2 => (2 * u.x, phiDeriv u.y)) :=
      (continuous_const.mul continuous_e2_x).prodMk (continuous_phiDeriv.comp continuous_e2_y)
    exact (e2Equiv.symm.toLinearMap.continuous_of_finiteDimensional).comp h1
  have hip_cont :=
    ((continuous_e2_x.comp continuous_fst).mul (continuous_e2_x.comp continuous_snd)).add
      ((continuous_e2_y.comp continuous_fst).mul (continuous_e2_y.comp continuous_snd))
  have hdenom_cont :=
    hip_cont.comp (hgrad_cont.prodMk continuous_id)
  obtain ⟨u₀, hu₀, hmin⟩ := hS.exists_isMinOn hSne hdenom_cont.continuousOn
  have hc₀ : 0 < ip (gradF u₀) u₀ := by
    have hu0_norm : ‖u₀‖ = 1 := by simpa [S, Metric.mem_sphere] using hu₀
    have hu0_ne : u₀ ≠ 0 := by intro h0; subst h0; simp at hu0_norm
    show 0 < 2 * u₀.x * u₀.x + phiDeriv u₀.y * u₀.y
    by_cases hx : u₀.x = 0
    · have hy : u₀.y ≠ 0 := fun h => hu0_ne (E2.ext_iff.mpr ⟨hx, h⟩)
      rw [hx]; simp only [mul_zero, zero_add]
      simpa [mul_comm] using phiDeriv_mul_pos hy
    · have h1 : 0 < 2 * u₀.x * u₀.x := by nlinarith [sq_pos_of_ne_zero hx]
      have h2 : 0 ≤ phiDeriv u₀.y * u₀.y := by
        by_cases hy : u₀.y = 0
        · simp [hy]
        · have hp : 0 < phiDeriv u₀.y * u₀.y := by simpa [mul_comm] using phiDeriv_mul_pos hy
          exact hp.le
      linarith
  set c₀ := ip (gradF u₀) u₀
  have hnum_cont :=
    (hip_cont.comp ((hgrad_cont.comp continuous_fst).prodMk continuous_snd)).abs
  obtain ⟨p₁, _, hmax⟩ := (hS.prod hS).exists_isMaxOn (hSne.prod hSne) hnum_cont.continuousOn
  set B := max |ip (gradF p₁.1) p₁.2| 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set M := 2 * (1 + B / c₀ + ε)
  have hM : 0 < M := by positivity
  have huc : UniformContinuousOn (fun u : E2 => (2 * u.x, phiDeriv u.y)) (Metric.closedBall (0 : E2) 3) :=
    (isCompact_closedBall (0 : E2) 3).uniformContinuousOn_of_continuous
      ((continuous_const.mul continuous_e2_x).prodMk
        (continuous_phiDeriv.comp continuous_e2_y)).continuousOn
  have hη : 0 < ε * c₀ / (6 * M) := by positivity
  obtain ⟨ρ, hρ, huc_ρ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε * c₀ / (6 * M)) hη
  let δ := min (1 / (2 * (B / c₀ + ε))) (min (1 / M) (ρ / (2 * M)))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ, fun t ht0 htδ u v hu hv => ?_⟩
  have huS : u ∈ S := by simpa [S, Metric.mem_sphere] using hu
  have hvS : v ∈ S := by simpa [S, Metric.mem_sphere] using hv
  have hnvS : -v ∈ S := by simpa [S, Metric.mem_sphere] using hv
  have hdu := isMinOn_iff.mp hmin u huS
  have hnum_v : _ ≤ B :=
    le_trans (isMaxOn_iff.mp hmax (u, v) ⟨huS, hvS⟩) (le_max_left _ _)
  have hnum_nv : _ ≤ B :=
    le_trans (isMaxOn_iff.mp hmax (u, -v) ⟨huS, hnvS⟩) (le_max_left _ _)
  obtain ⟨ht₁, ht₂₃⟩ := le_min_iff.mp htδ
  obtain ⟨ht₂, ht₃⟩ := le_min_iff.mp ht₂₃
  have hplus := uniformlySmooth_step hε hc₀ hB hρ ht0 huc_ρ ht₁ ht₂ ht₃ hu hv hdu hnum_v
  have hminus := uniformlySmooth_step hε hc₀ hB hρ ht0 huc_ρ ht₁ ht₂ ht₃
    hu (by rwa [norm_neg]) hdu hnum_nv
  have hip_neg : ip (gradF u) (-v) = -ip (gradF u) v := by
    change 2 * u.x * (-v.x) + phiDeriv u.y * (-v.y) = -(2 * u.x * v.x + phiDeriv u.y * v.y)
    ring
  have hsub_eq : u + t • (-v) = u - t • v := by rw [smul_neg, sub_eq_add_neg]
  rw [hsub_eq, hip_neg, neg_div] at hminus
  linarith

private lemma not_convexOfPowerType_E2 : ¬ OMA.S_mo_296883.IsConvexOfPowerType E2 := by
  rintro ⟨C, p, hC, hp, hpow⟩
  let e2 : E2 := ⟨0, 1⟩
  have he2_ne : e2 ≠ 0 := by
    intro h
    have h1 : (1 : ℝ) = 0 := congrArg E2.y h
    norm_num at h1
  have he2_pos : 0 < ‖e2‖ := luxNorm_pos_of_ne_zero he2_ne
  set cy := 2 * ‖e2‖
  have hcy : 0 < cy := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (p / 2)
  have hmp : 0 < (2 * m : ℝ) - p := by linarith
  let t := min (1 / 2) (min (1 / cy) ((C * cy ^ p / (Nat.factorial m : ℝ) / 2) ^ (1 / ((2 * m : ℝ) - p))))
  have ht_pos : 0 < t :=
    lt_min (by norm_num) (lt_min (by positivity) (rpow_pos_of_pos (by positivity) _))
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_cy : cy * t ≤ 2 := by
    have : t ≤ 1 / cy := le_trans (min_le_right _ _) (min_le_left _ _)
    have : cy * t ≤ 1 := by
      calc cy * t ≤ cy * (1 / cy) := mul_le_mul_of_nonneg_left this hcy.le
        _ = 1 := by field_simp [hcy.ne']
    linarith
  have ht_small : t ^ ((2 * m : ℝ) - p) < C * cy ^ p / (Nat.factorial m : ℝ) := by
    have hle : t ≤ (C * cy ^ p / (Nat.factorial m : ℝ) / 2) ^ (1 / ((2 * m : ℝ) - p)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hconst_pos : 0 < C * cy ^ p / (Nat.factorial m : ℝ) := by positivity
    calc
      t ^ ((2 * m : ℝ) - p)
          ≤ ((C * cy ^ p / (Nat.factorial m : ℝ) / 2) ^ (1 / ((2 * m : ℝ) - p))) ^
              ((2 * m : ℝ) - p) := rpow_le_rpow ht_pos.le hle hmp.le
      _ = C * cy ^ p / (Nat.factorial m : ℝ) / 2 := by
        rw [← rpow_mul (by positivity), one_div_mul_cancel hmp.ne', rpow_one]
      _ < C * cy ^ p / (Nat.factorial m : ℝ) := by linarith
  have hexp_lt : exp (-1 / t ^ 2) < 1 := by
    rw [exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  set xt := sqrt (1 - exp (-1 / t ^ 2))
  have hxt_pos : 0 < xt := sqrt_pos.mpr (by linarith)
  have hxt_le : xt ≤ 1 := sqrt_le_one.mpr (by linarith [exp_pos (-1 / t ^ 2)])
  let u : E2 := ⟨xt, t⟩
  let v : E2 := ⟨xt, -t⟩
  have hu : ‖u‖ = 1 := by
    rw [e2_norm_def, luxNorm_eq_one_iff]
    show xt ^ 2 + phi t = 1
    rw [sq_sqrt (by linarith), phi_eq_exp ht_pos ht_half]
    ring
  have hv : ‖v‖ = 1 := by
    rw [e2_norm_def, luxNorm_eq_one_iff]
    show xt ^ 2 + phi (-t) = 1
    rw [sq_sqrt (by linarith), phi_neg, phi_eq_exp ht_pos ht_half]
    ring
  have huv_eq : u - v = (2 * t) • e2 := by
    rw [E2.ext_iff]
    constructor
    · change xt - xt = 2 * t * 0; ring
    · change t - (-t) = 2 * t * 1; ring
  have huv_norm : ‖u - v‖ = cy * t := by
    rw [huv_eq, norm_smul, norm_eq_abs, abs_of_pos (by positivity)]
    simp only [cy]; ring
  have hmid_eq : (2 : ℝ)⁻¹ • (u + v) = xt • (⟨1, 0⟩ : E2) := by
    rw [E2.ext_iff]
    constructor
    · change (2 : ℝ)⁻¹ * (xt + xt) = xt * 1; ring
    · change (2 : ℝ)⁻¹ * (t + -t) = xt * 0; ring
  have he1_norm : ‖(⟨1, 0⟩ : E2)‖ = 1 :=
    luxNorm_eq_one_iff.mpr (by simp [F, phi_zero])
  have hmid_norm : ‖(2 : ℝ)⁻¹ • (u + v)‖ = xt := by
    rw [hmid_eq, norm_smul, norm_eq_abs, abs_of_pos hxt_pos, he1_norm, mul_one]
  have hbound := hpow (cy * t) (by positivity) ht_cy u v hu hv (by rw [huv_norm])
  rw [hmid_norm] at hbound
  have h1_sub_xt : 1 - xt ≤ exp (-1 / t ^ 2) := by
    have hsq : xt ^ 2 = 1 - exp (-1 / t ^ 2) := sq_sqrt (by linarith)
    nlinarith
  have hexp_upper : exp (-1 / t ^ 2) ≤ (Nat.factorial m : ℝ) * t ^ (2 * m) := by
    have h1 : (1 / t ^ 2) ^ m / (Nat.factorial m : ℝ) ≤ exp (1 / t ^ 2) :=
      pow_div_factorial_le_exp (1 / t ^ 2) (by positivity) m
    have h2 : exp (-1 / t ^ 2) = (exp (1 / t ^ 2))⁻¹ := by
      rw [← exp_neg]; congr 1; ring
    rw [h2]
    have hpos : 0 < (1 / t ^ 2) ^ m / (Nat.factorial m : ℝ) := by positivity
    calc
      (exp (1 / t ^ 2))⁻¹ ≤ ((1 / t ^ 2) ^ m / (Nat.factorial m : ℝ))⁻¹ :=
        inv_anti₀ hpos h1
      _ = (Nat.factorial m : ℝ) * t ^ (2 * m) := by
        rw [inv_div, one_div_pow, ← pow_mul]; field_simp [ht_pos.ne']
  have hcomb : C * (cy * t) ^ p ≤ (Nat.factorial m : ℝ) * t ^ (2 * m) :=
    le_trans hbound (le_trans h1_sub_xt hexp_upper)
  have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
  have hrpow : (cy * t) ^ p = cy ^ p * t ^ p := mul_rpow hcy.le ht_pos.le
  have ht2m : t ^ (2 * m) = t ^ ((2 * m : ℝ) - p) * t ^ p := by
    rw [← rpow_natCast t (2 * m), ← rpow_add ht_pos]
    congr 1; push_cast; ring
  rw [hrpow, ht2m] at hcomb
  have htp : 0 < t ^ p := rpow_pos_of_pos ht_pos p
  have hcancel : C * cy ^ p ≤ (Nat.factorial m : ℝ) * t ^ ((2 * m : ℝ) - p) := by
    have : C * cy ^ p * t ^ p ≤ (Nat.factorial m : ℝ) * t ^ ((2 * m : ℝ) - p) * t ^ p := by
      linarith
    exact le_of_mul_le_mul_right this htp
  have hcontra : C * cy ^ p / (Nat.factorial m : ℝ) ≤ t ^ ((2 * m : ℝ) - p) :=
    (div_le_iff₀ hfac_pos).mpr (by linarith)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_296883.main := by
  refine ⟨E2, inferInstance, inferInstance, FiniteDimensional.complete ℝ E2,
    uniformConvex_E2, uniformlySmooth_E2, not_convexOfPowerType_E2⟩
