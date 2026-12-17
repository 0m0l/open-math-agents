import OMAStatements.S_mo_337264

open OMA.S_mo_337264 Filter Topology MeasureTheory

lemma cmp0 (f : ℝ → ℝ) (hf : Differentiable ℝ f) (δ : ℝ)
    (hf' : ∀ t ∈ Set.Icc (0:ℝ) δ, deriv f t ≤ 0) : ∀ y ∈ Set.Icc (0:ℝ) δ, f y ≤ f 0 := by
  intro y hy
  have h := antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) δ) hf.continuous.continuousOn
    hf.differentiableOn (fun x hx => hf' x (interior_subset hx))
  exact h ⟨le_rfl, hy.1.trans hy.2⟩ hy hy.1

lemma diffs (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u) : Differentiable ℝ u ∧ Differentiable ℝ (deriv u) := by
  refine ⟨hu.differentiable (by norm_num), ?_⟩
  have h2 : ContDiff ℝ (1 + 1) u := by rw [one_add_one_eq_two]; exact hu
  have := (contDiff_succ_iff_deriv.mp h2).2.2
  exact this.differentiable (by norm_num)

lemma taylor_small (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u) (h0 : deriv u 0 = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ Set.Icc (0:ℝ) δ,
      |u y - u 0 - deriv (deriv u) 0 * y ^ 2 / 2| ≤ ε * y ^ 2 := by
  obtain ⟨hd, hd2⟩ := diffs u hu
  have hder : HasDerivAt (deriv u) (deriv (deriv u) 0) 0 := (hd2 0).hasDerivAt
  rw [hasDerivAt_iff_isLittleO] at hder
  have hev := hder.def hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have key : ∀ t ∈ Set.Icc (0:ℝ) (δ / 2), |deriv u t - deriv (deriv u) 0 * t| ≤ ε * t := by
    intro t ht
    have := hball (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])
    simpa [h0, abs_of_nonneg ht.1, mul_comm] using this
  refine ⟨δ / 2, by positivity, ?_⟩
  set a := deriv (deriv u) 0 with ha
  have hP : ∀ t, HasDerivAt (fun y => u y - u 0 - a * y ^ 2 / 2 - ε * y ^ 2 / 2)
      (deriv u t - a * t - ε * t) t := by
    intro t
    have h1 := (hd t).hasDerivAt
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have := ((h1.sub_const (u 0)).sub (h2.const_mul a |>.div_const 2)).sub (h2.const_mul ε |>.div_const 2)
    exact this.congr_deriv (by ring)
  have hQ : ∀ t, HasDerivAt (fun y => -(u y - u 0 - a * y ^ 2 / 2) - ε * y ^ 2 / 2)
      (-(deriv u t - a * t) - ε * t) t := by
    intro t
    have h1 := (hd t).hasDerivAt
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have := (((h1.sub_const (u 0)).sub (h2.const_mul a |>.div_const 2)).neg).sub (h2.const_mul ε |>.div_const 2)
    exact this.congr_deriv (by ring)
  have c1 := cmp0 _ (fun t => (hP t).differentiableAt) (δ / 2) (by
    intro t ht
    rw [(hP t).deriv]
    have := key t ht
    have := (abs_le.mp this).2
    linarith)
  have c2 := cmp0 _ (fun t => (hQ t).differentiableAt) (δ / 2) (by
    intro t ht
    rw [(hQ t).deriv]
    have := key t ht
    have := (abs_le.mp this).1
    linarith)
  intro y hy
  have e1 := c1 y hy
  have e2 := c2 y hy
  simp only [sub_self, mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, neg_zero] at e1 e2
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  rw [abs_le]
  constructor <;> nlinarith

lemma bound_all (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u) (h0 : deriv u 0 = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Set.Ioc (0:ℝ) 1,
      |u y - u 0 - deriv (deriv u) 0 * y ^ 2 / 2| ≤ ε * y ^ 2 + C * y ^ 3 := by
  obtain ⟨δ0, hδ0, hδ⟩ := taylor_small u hu h0 ε hε
  have hcont : Continuous (fun y => u y - u 0 - deriv (deriv u) 0 * y ^ 2 / 2) := by
    have := (diffs u hu).1.continuous
    fun_prop
  have hδpos : 0 < min δ0 1 := lt_min hδ0 one_pos
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := min δ0 1) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨|M| / (min δ0 1) ^ 3, by positivity, ?_⟩
  intro y hy
  by_cases hyδ : y ≤ min δ0 1
  · have h1 := hδ y ⟨hy.1.le, hyδ.trans (min_le_left _ _)⟩
    have : 0 ≤ |M| / (min δ0 1) ^ 3 * y ^ 3 := by have := hy.1; positivity
    linarith
  · push Not at hyδ
    have h1 := hM y ⟨hyδ.le, hy.2⟩
    rw [Real.norm_eq_abs] at h1
    have h3 : (min δ0 1) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hδpos.le hyδ.le 3
    have h4 : |M| ≤ |M| / (min δ0 1) ^ 3 * y ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [abs_nonneg M]
    have : 0 ≤ ε * y ^ 2 := by positivity
    have := le_abs_self M
    linarith

lemma int_rpow (r : ℝ) (hr : -1 < r) :
    ∫ y in Set.Ioo (0:ℝ) 1, y ^ r = 1 / (r + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl hr), Real.zero_rpow (by linarith : r + 1 ≠ 0)]
  simp

lemma intble_rpow (r : ℝ) (hr : -1 < r) :
    IntegrableOn (fun y : ℝ => y ^ r) (Set.Ioo (0:ℝ) 1) :=
  (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr hr

lemma part1 (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u) (hb : deriv u 0 ≠ 0) (s : ℝ) (hs : 1 / 2 ≤ s) :
    ¬ IntegrableOn (fun y : ℝ => (u 0 - u y) / |0 - y| ^ (1 + 2 * s)) (Set.Ioo 0 1) := by
  intro H
  obtain ⟨hd, -⟩ := diffs u hu
  have hbpos : 0 < |deriv u 0| := abs_pos.mpr hb
  have hder : HasDerivAt u (deriv u 0) 0 := (hd 0).hasDerivAt
  rw [hasDerivAt_iff_isLittleO] at hder
  have hev := hder.def (half_pos hbpos)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set δ' := min (δ / 2) 1 with hδ'
  have hδ'pos : 0 < δ' := lt_min (by positivity) one_pos
  have H' : IntegrableOn (fun y : ℝ => (u 0 - u y) / |0 - y| ^ (1 + 2 * s)) (Set.Ioo 0 δ') :=
    H.mono_set (Set.Ioo_subset_Ioo le_rfl (min_le_right _ _))
  have H2 : IntegrableOn (fun y : ℝ => y ^ (-(2 * s))) (Set.Ioo 0 δ') := by
    have hm : Measurable (fun y : ℝ => y ^ (-(2 * s))) := measurable_id.pow_const _
    refine Integrable.mono' (H'.norm.const_mul (2 / |deriv u 0|)) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hy0 : 0 < y := hy.1
    have hyδ : y < δ := by
      have := hy.2
      have : δ' ≤ δ / 2 := min_le_left _ _
      linarith
    have h1 := hball (y := y) (by rw [Real.dist_eq, sub_zero, abs_of_pos hy0]; exact hyδ)
    simp only [Real.norm_eq_abs, sub_zero, smul_eq_mul, abs_of_pos hy0] at h1
    have h2 : |deriv u 0| / 2 * y ≤ |u y - u 0| := by
      have : |deriv u 0 * y| = |deriv u 0| * y := by rw [abs_mul, abs_of_pos hy0]
      have h3 := abs_sub_abs_le_abs_sub (deriv u 0 * y) (u y - u 0)
      rw [abs_sub_comm (deriv u 0 * y)] at h3
      have h4 : |u y - u 0 - deriv u 0 * y| ≤ |deriv u 0| / 2 * y := by
        have : u y - u 0 - (y * deriv u 0) = u y - u 0 - deriv u 0 * y := by ring
        rw [← this]; exact h1
      nlinarith
    have hYpos : 0 < y ^ (1 + 2 * s) := Real.rpow_pos_of_pos hy0 _
    have e : y ^ (-(2 * s)) = y / y ^ (1 + 2 * s) := by
      rw [show -(2 * s) = 1 - (1 + 2 * s) by ring, Real.rpow_sub hy0, Real.rpow_one]
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hy0 _), e]
    simp only [Real.norm_eq_abs, zero_sub, abs_neg, abs_of_pos hy0, norm_div,
      abs_of_pos hYpos]
    have h5 : y ≤ 2 / |deriv u 0| * |u 0 - u y| := by
      rw [abs_sub_comm, div_mul_eq_mul_div, le_div_iff₀ hbpos]
      nlinarith
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h5 hYpos.le
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hδ'pos).mp H2
  linarith

lemma pow_id (y s : ℝ) (hy : 0 < y) :
    y ^ (1 - 2 * s) = y ^ 2 / y ^ (1 + 2 * s) ∧ y ^ (2 - 2 * s) = y ^ 3 / y ^ (1 + 2 * s) := by
  constructor
  · rw [show 1 - 2 * s = (2:ℝ) - (1 + 2 * s) by ring, Real.rpow_sub hy, Real.rpow_two]
  · rw [show 2 - 2 * s = (3:ℝ) - (1 + 2 * s) by ring, Real.rpow_sub hy]
    congr 1
    exact_mod_cast Real.rpow_natCast y 3

lemma int_phi (φ : ℝ → ℝ) (hφ : Continuous φ) (ε C : ℝ)
    (hb : ∀ y ∈ Set.Ioc (0:ℝ) 1, |φ y| ≤ ε * y ^ 2 + C * y ^ 3) (s : ℝ) (hs : s < 1) :
    IntegrableOn (fun y : ℝ => φ y / y ^ (1 + 2 * s)) (Set.Ioo 0 1) ∧
    |∫ y in Set.Ioo (0:ℝ) 1, φ y / y ^ (1 + 2 * s)| ≤ ε / (2 - 2 * s) + C / (3 - 2 * s) := by
  have i1 := intble_rpow (1 - 2 * s) (by linarith)
  have i2 := intble_rpow (2 - 2 * s) (by linarith)
  have hg : IntegrableOn (fun y : ℝ => ε * y ^ (1 - 2 * s) + C * y ^ (2 - 2 * s))
      (Set.Ioo 0 1) := (i1.const_mul ε).add (i2.const_mul C)
  have hm : AEStronglyMeasurable (fun y : ℝ => φ y / y ^ (1 + 2 * s)) (volume.restrict (Set.Ioo 0 1)) :=
    (hφ.measurable.div (measurable_id.pow_const _)).aestronglyMeasurable
  have hle : ∀ᵐ y ∂(volume.restrict (Set.Ioo (0:ℝ) 1)),
      ‖φ y / y ^ (1 + 2 * s)‖ ≤ ε * y ^ (1 - 2 * s) + C * y ^ (2 - 2 * s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hy0 : 0 < y := hy.1
    have hYpos : 0 < y ^ (1 + 2 * s) := Real.rpow_pos_of_pos hy0 _
    obtain ⟨e1, e2⟩ := pow_id y s hy0
    rw [e1, e2, Real.norm_eq_abs, abs_div, abs_of_pos hYpos, ← mul_div_assoc, ← mul_div_assoc,
      ← add_div]
    exact div_le_div_of_nonneg_right (hb y ⟨hy0, hy.2.le⟩) hYpos.le
  refine ⟨Integrable.mono' hg hm hle, ?_⟩
  have := norm_integral_le_of_norm_le hg hle
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  rw [integral_add (i1.const_mul ε) (i2.const_mul C), integral_const_mul, integral_const_mul,
    int_rpow _ (by linarith), int_rpow _ (by linarith)]
  have h1 : (1 - 2 * s) + 1 = 2 - 2 * s := by ring
  have h2 : (2 - 2 * s) + 1 = 3 - 2 * s := by ring
  rw [h1, h2]
  ring

lemma part2 (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u) (h0 : deriv u 0 = 0) :
    Tendsto (fun s : ℝ => (1 - s) * ∫ y in Set.Ioo (0 : ℝ) 1, (u 0 - u y) / |0 - y| ^ (1 + 2 * s))
      (𝓝[<] 1) (𝓝 (-(deriv (deriv u) 0) / 4)) := by
  obtain ⟨hd, -⟩ := diffs u hu
  set a := deriv (deriv u) 0 with ha
  set φ : ℝ → ℝ := fun y => u y - u 0 - a * y ^ 2 / 2 with hφ
  have hφc : Continuous φ := by
    have := hd.continuous
    simp only [hφ]
    fun_prop
  have hrep : ∀ ε C : ℝ, (∀ y ∈ Set.Ioc (0:ℝ) 1, |φ y| ≤ ε * y ^ 2 + C * y ^ 3) →
      ∀ s : ℝ, s < 1 → ∫ y in Set.Ioo (0 : ℝ) 1, (u 0 - u y) / |0 - y| ^ (1 + 2 * s) =
        -(∫ y in Set.Ioo (0:ℝ) 1, φ y / y ^ (1 + 2 * s)) - a / 2 * (1 / (2 - 2 * s)) := by
    intro ε C hb s hs
    have hint := (int_phi φ hφc ε C hb s hs).1
    have i1 := intble_rpow (1 - 2 * s) (by linarith)
    calc ∫ y in Set.Ioo (0 : ℝ) 1, (u 0 - u y) / |0 - y| ^ (1 + 2 * s)
        = ∫ y in Set.Ioo (0 : ℝ) 1, (-(φ y / y ^ (1 + 2 * s)) - a / 2 * y ^ (1 - 2 * s)) := by
          refine setIntegral_congr_fun measurableSet_Ioo (fun y hy => ?_)
          have hy0 : 0 < y := hy.1
          have hYpos : 0 < y ^ (1 + 2 * s) := Real.rpow_pos_of_pos hy0 _
          have e1 := (pow_id y s hy0).1
          simp only [zero_sub, abs_neg, abs_of_pos hy0, hφ]
          rw [e1]
          field_simp
          ring
      _ = -(∫ y in Set.Ioo (0:ℝ) 1, φ y / y ^ (1 + 2 * s)) - a / 2 * (1 / (2 - 2 * s)) := by
          rw [integral_sub hint.fun_neg (i1.const_mul (a / 2)), integral_neg, integral_const_mul,
            int_rpow _ (by linarith)]
          congr 3
          ring
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro e he
  obtain ⟨C, hC0, hC⟩ := bound_all u hu h0 (e / 4) (by positivity)
  have hC' : ∀ y ∈ Set.Ioc (0:ℝ) 1, |φ y| ≤ e / 4 * y ^ 2 + C * y ^ 3 := hC
  refine ⟨min (1 / 4) (e / (4 * (C + 1))), by positivity, ?_⟩
  intro s hs hdist
  have hs1 : s < 1 := hs
  have hd1 : 1 - s < min (1 / 4) (e / (4 * (C + 1))) := by
    rw [Real.dist_eq, abs_of_neg (by linarith)] at hdist
    linarith
  have hd2 : 1 - s < 1 / 4 := lt_of_lt_of_le hd1 (min_le_left _ _)
  have hd3 : 1 - s < e / (4 * (C + 1)) := lt_of_lt_of_le hd1 (min_le_right _ _)
  have hI := (int_phi φ hφc (e / 4) C hC' s hs1).2
  have hpos : 0 < 1 - s := by linarith
  have hdiff : (1 - s) * (∫ y in Set.Ioo (0 : ℝ) 1, (u 0 - u y) / |0 - y| ^ (1 + 2 * s)) -
      (-a / 4) = -((1 - s) * ∫ y in Set.Ioo (0:ℝ) 1, φ y / y ^ (1 + 2 * s)) := by
    rw [hrep (e / 4) C hC' s hs1]
    have : (2 - 2 * s) ≠ 0 := by linarith
    field_simp
    ring
  rw [Real.dist_eq, hdiff, abs_neg, abs_mul, abs_of_pos hpos]
  have h3 : e / 4 / (2 - 2 * s) = e / 4 / 2 / (1 - s) := by
    have : 1 - s ≠ 0 := hpos.ne'
    rw [show 2 - 2 * s = 2 * (1 - s) by ring]
    field_simp
  have h4 : C / (3 - 2 * s) ≤ C := div_le_self hC0 (by linarith)
  have h5 : (1 - s) * (e / 4 / (2 - 2 * s)) = e / 8 := by
    rw [h3]; field_simp; ring
  have h6 : (1 - s) * C < e / 4 := by
    have : (1 - s) * (C + 1) < e / 4 := by
      rw [lt_div_iff₀ (by positivity)] at hd3
      linarith
    nlinarith
  calc (1 - s) * |∫ y in Set.Ioo (0:ℝ) 1, φ y / y ^ (1 + 2 * s)|
      ≤ (1 - s) * (e / 4 / (2 - 2 * s) + C / (3 - 2 * s)) :=
        mul_le_mul_of_nonneg_left hI hpos.le
    _ = e / 8 + (1 - s) * (C / (3 - 2 * s)) := by rw [mul_add, h5]
    _ ≤ e / 8 + (1 - s) * C := by gcongr
    _ < e := by linarith

theorem OMA.solution : type_of% @OMA.S_mo_337264.main :=
  fun u hu => ⟨fun hb s hs _ => part1 u hu hb s hs, fun h0 => part2 u hu h0⟩
