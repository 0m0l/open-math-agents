import OMAStatements.S_mo_326846


/-!
Area lower bounds for absolutely continuous profiles of revolution, including
the width-sensitive bound for a prescribed volume.
-/

namespace RevolvedSlab

open Filter Function MeasureTheory Set
open scoped Interval NNReal Topology

noncomputable def horizontal (l u : ℝ) : ℝ :=
  max (1 - l + l * u ^ 2) 0

noncomputable def vertical (l u : ℝ) : ℝ :=
  Real.sqrt (u ^ 2 - horizontal l u ^ 2)

noncomputable def calibrationMoment (l : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, vertical l u

noncomputable def normalizedArea (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  y x * Real.sqrt (1 + deriv y x ^ 2)

noncomputable def areaBound (l v width j m : ℝ) : ℝ :=
  l * v / m + width * m * (1 - l) + 2 * m ^ 2 * j

theorem continuous_horizontal (l : ℝ) : Continuous (horizontal l) := by
  unfold horizontal
  fun_prop

theorem continuous_vertical (l : ℝ) : Continuous (vertical l) := by
  unfold vertical
  exact ((continuous_id.pow 2).sub ((continuous_horizontal l).pow 2)).sqrt

theorem horizontal_le {l u : ℝ} (hl : 1 ≤ l) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    horizontal l u ≤ u := by
  unfold horizontal
  apply max_le _ hu
  have hl' : 1 ≤ l * (1 + u) := by nlinarith
  have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu') (sub_nonpos.mpr hl')
  nlinarith

theorem calibration_point {l u : ℝ} (hl : 1 ≤ l) (hu : 0 ≤ u) (hu' : u ≤ 1) (d : ℝ) :
    horizontal l u + vertical l u * |d| ≤ u * Real.sqrt (1 + d ^ 2) := by
  have hp0 : 0 ≤ horizontal l u := le_max_right _ _
  have hp := horizontal_le hl hu hu'
  have hq : 0 ≤ vertical l u := Real.sqrt_nonneg _
  have hsq : (vertical l u) ^ 2 = u ^ 2 - (horizontal l u) ^ 2 := by
    unfold vertical
    apply Real.sq_sqrt
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (add_nonneg hu hp0)]
  have hn : (Real.sqrt (1 + d ^ 2)) ^ 2 = 1 + d ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hgap :
      (horizontal l u + vertical l u * |d|) ^ 2 +
          (vertical l u - horizontal l u * |d|) ^ 2 =
        (u * Real.sqrt (1 + d ^ 2)) ^ 2 := by
    calc
      _ = ((horizontal l u) ^ 2 + (vertical l u) ^ 2) * (1 + |d| ^ 2) := by ring
      _ = _ := by rw [hsq, sq_abs, mul_pow, hn]; ring
  have hR : 0 ≤ u * Real.sqrt (1 + d ^ 2) := mul_nonneg hu (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg (vertical l u - horizontal l u * |d|)]

/-- Composing an absolutely continuous profile with a function that is Lipschitz on its range. -/
theorem comp_lipschitz_of_ac {a b : ℝ} {y F : ℝ → ℝ} {s : Set ℝ} {K : ℝ≥0}
    (hy : AbsolutelyContinuousOnInterval y a b) (hF : LipschitzOnWith K F s)
    (hmap : MapsTo y (uIcc a b) s) :
    AbsolutelyContinuousOnInterval (F ∘ y) a b := by
  unfold AbsolutelyContinuousOnInterval at *
  apply squeeze_zero' ?_ ?_ (by simpa using hy.const_mul (K : ℝ))
  · exact Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg
  rw [eventually_inf_principal]
  filter_upwards with ⟨n, I⟩ hI
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  exact hF.dist_le_mul _ (hmap (hI.1 i hi).1) _ (hmap (hI.1 i hi).2)

theorem abs_deriv_integral_ge_double_primitive {a b r c : ℝ} {y k : ℝ → ℝ}
    (hc : c ∈ Icc a b) (hr : 0 ≤ r) (hy : AbsolutelyContinuousOnInterval y a b)
    (hmap : MapsTo y (Icc a b) (Icc 0 r)) (ha : y a = 0) (hb : y b = 0) (hmax : y c = r)
    (hk : Continuous k) (hkn : ∀ t, 0 ≤ k t) :
    2 * (∫ t in (0 : ℝ)..r, k t) ≤ ∫ x in a..b, k (y x) * |deriv y x| := by
  have hab : a ≤ b := hc.1.trans hc.2
  let F (z : ℝ) := ∫ t in (0 : ℝ)..z, k t
  have hFd (z : ℝ) : HasDerivAt F (k z) z :=
    intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable _ _)
      hk.stronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
  have hF : ContDiff ℝ 1 F := contDiff_one_iff_deriv.2
    ⟨fun z => (hFd z).differentiableAt, by convert hk using 1; exact funext fun z => (hFd z).deriv⟩
  obtain ⟨K, hFL⟩ := hF.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_Icc 0 r) isCompact_Icc
  have hyF : AbsolutelyContinuousOnInterval (F ∘ y) a b :=
    comp_lipschitz_of_ac hy hFL (by rwa [uIcc_of_le hab])
  have hac : uIcc a c ⊆ uIcc a b := by
    rw [uIcc_of_le hc.1, uIcc_of_le hab]
    exact Icc_subset_Icc le_rfl hc.2
  have hcb : uIcc c b ⊆ uIcc a b := by
    rw [uIcc_of_le hc.2, uIcc_of_le hab]
    exact Icc_subset_Icc hc.1 le_rfl
  have hdiff : ∀ᵐ x ∂volume, x ∈ uIcc a b →
      |deriv (F ∘ y) x| = k (y x) * |deriv y x| := by
    filter_upwards [hy.ae_differentiableAt] with x hx hxi
    rw [((hFd (y x)).comp x (hx hxi).hasDerivAt).deriv, abs_mul, abs_of_nonneg (hkn _)]
  have hmul {u v : ℝ} (hsub : uIcc u v ⊆ uIcc a b) :
      (∫ x in u..v, |deriv (F ∘ y) x|) = ∫ x in u..v, k (y x) * |deriv y x| := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hdiff] with x hx hx'
    exact hx (hsub (uIoc_subset_uIcc hx'))
  have h₁ := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := deriv (F ∘ y)) hc.1
  have h₂ := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := deriv (F ∘ y)) hc.2
  rw [(hyF.mono hac).integral_deriv_eq_sub, hmul hac] at h₁
  rw [(hyF.mono hcb).integral_deriv_eq_sub, hmul hcb] at h₂
  have hF0 : F 0 = 0 := by simp [F]
  have hFr : 0 ≤ F r := intervalIntegral.integral_nonneg hr fun x _ => hkn x
  simp only [Function.comp_apply, ha, hb, hmax, hF0, sub_zero, zero_sub, abs_neg,
    abs_of_nonneg hFr] at h₁ h₂
  have hI : IntervalIntegrable (fun x => k (y x) * |deriv y x|) volume a b :=
    hy.intervalIntegrable_deriv.abs.continuousOn_mul (hk.comp_continuousOn hy.continuousOn)
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (hI.mono hac le_rfl) (hI.mono hcb le_rfl)
  change 2 * F r ≤ _
  linarith

theorem area_intervalIntegrable {a b : ℝ} {y : ℝ → ℝ} (hy : AbsolutelyContinuousOnInterval y a b) :
    IntervalIntegrable (normalizedArea y) volume a b := by
  let μ := volume.restrict (Ι a b)
  have hyM := (hy.continuousOn.mono uIoc_subset_uIcc).aemeasurable measurableSet_uIoc
    (μ := volume)
  have hdM : Measurable (deriv y) := measurable_deriv y
  have hM : AEStronglyMeasurable (normalizedArea y) μ :=
    (hyM.mul ((aemeasurable_const.add (hdM.aemeasurable.pow_const 2)).sqrt)).aestronglyMeasurable
  have hi : IntervalIntegrable (fun x => |y x| * (1 + |deriv y x|)) volume a b :=
    (intervalIntegrable_const.add hy.intervalIntegrable_deriv.abs).continuousOn_mul hy.continuousOn.abs
  apply intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp hi).mono' hM ?_)
  filter_upwards with x
  have hS : Real.sqrt (1 + deriv y x ^ 2) ≤ 1 + |deriv y x| := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    rw [add_sq, sq_abs]
    linarith [abs_nonneg (deriv y x)]
  simp only [normalizedArea, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left hS (abs_nonneg _)

theorem sharp_area_lower {a b c m l : ℝ} {y : ℝ → ℝ}
    (hc : c ∈ Icc a b) (hm : 0 < m) (hl : 1 ≤ l) (hy : AbsolutelyContinuousOnInterval y a b)
    (hmap : MapsTo y (Icc a b) (Icc 0 m)) (ha : y a = 0) (hb : y b = 0) (hmax : y c = m) :
    let bound := areaBound l (∫ x in a..b, y x ^ 2) (b - a) (calibrationMoment l) m
    let area := ∫ x in a..b, normalizedArea y x
    bound ≤ area ∧ (1 < l → bound < area) := by
  dsimp only
  have hab : a ≤ b := hc.1.trans hc.2
  let H (z : ℝ) := m * horizontal l (z / m)
  let K (z : ℝ) := m * vertical l (z / m)
  let hp (x : ℝ) := (1 - l) * m + (l / m) * y x ^ 2
  have hH : Continuous H := continuous_const.mul ((continuous_horizontal l).comp
    (continuous_id.div_const m))
  have hK : Continuous K := continuous_const.mul ((continuous_vertical l).comp
    (continuous_id.div_const m))
  have hKn (z : ℝ) : 0 ≤ K z := mul_nonneg hm.le (Real.sqrt_nonneg _)
  have hiY : ContinuousOn y (Icc a b) := by simpa [uIcc_of_le hab] using hy.continuousOn
  have hiH : IntervalIntegrable (fun x => H (y x)) volume a b :=
    (hH.comp_continuousOn hiY).intervalIntegrable_of_Icc hab
  have hiK : IntervalIntegrable (fun x => K (y x) * |deriv y x|) volume a b :=
    hy.intervalIntegrable_deriv.abs.continuousOn_mul (hK.comp_continuousOn hy.continuousOn)
  have hPc : ContinuousOn hp (Icc a b) :=
    continuousOn_const.add (continuousOn_const.mul (hiY.pow 2))
  have hiP : IntervalIntegrable hp volume a b := hPc.intervalIntegrable_of_Icc hab
  have hsplit : (∫ x in a..b, H (y x) + K (y x) * |deriv y x|) ≤
      ∫ x in a..b, normalizedArea y x := by
    apply intervalIntegral.integral_mono_on hab (hiH.add hiK) (area_intervalIntegrable hy)
    intro x hx
    have hr := hmap hx
    have hp := calibration_point hl (div_nonneg hr.1 hm.le)
      ((div_le_iff₀ hm).2 (by simpa using hr.2)) (deriv y x)
    have h := mul_le_mul_of_nonneg_left hp hm.le
    have he : m * (y x / m * Real.sqrt (1 + deriv y x ^ 2)) =
        y x * Real.sqrt (1 + deriv y x ^ 2) := by field_simp [hm.ne']
    rw [he] at h
    simpa only [H, K, normalizedArea, mul_add, mul_assoc] using h
  have hHcmp (x : ℝ) : hp x ≤ H (y x) := by
    have h := mul_le_mul_of_nonneg_left (le_max_left (1 - l + l * (y x / m) ^ 2) 0)
      hm.le
    have e : hp x = m * (1 - l + l * (y x / m) ^ 2) := by dsimp [hp]; field_simp [hm.ne']
    simpa only [e, H, horizontal] using h
  have hH' : (∫ x in a..b, hp x) ≤ ∫ x in a..b, H (y x) :=
    intervalIntegral.integral_mono_on hab hiP hiH (fun x _ => hHcmp x)
  have hHlt (hlt : 1 < l) : (∫ x in a..b, hp x) < ∫ x in a..b, H (y x) := by
    have hab' : a < b := by
      apply lt_of_le_of_ne hab
      intro he
      have hca : c = a := le_antisymm (he ▸ hc.2) hc.1
      rw [hca, ha] at hmax
      linarith
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hab' hPc (hH.comp_continuousOn hiY) (fun x _ => hHcmp x) ⟨a, ⟨le_rfl, hab⟩, ?_⟩
    have hs : 1 - l < 0 := sub_neg.mpr hlt
    simpa [hp, H, horizontal, ha, max_eq_right hs.le] using mul_neg_of_neg_of_pos hs hm
  have hK' := abs_deriv_integral_ge_double_primitive hc hm.le hy hmap ha hb hmax hK hKn
  have hKi : (∫ x in (0 : ℝ)..m, K x) = m ^ 2 * calibrationMoment l := by
    unfold K calibrationMoment
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (vertical l) hm.ne']
    simp [hm.ne', smul_eq_mul, pow_two, mul_assoc]
  rw [hKi] at hK'
  have hiD : IntervalIntegrable (fun x => y x ^ 2) volume a b :=
    (hiY.pow 2).intervalIntegrable_of_Icc hab
  have hpI : (∫ x in a..b, hp x) = (b - a) * ((1 - l) * m) +
      (l / m) * ∫ x in a..b, y x ^ 2 := by
    dsimp [hp]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hiD.const_mul (l / m)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    rfl
  rw [hpI] at hH'
  rw [intervalIntegral.integral_add hiH hiK] at hsplit
  unfold areaBound
  have he : l * (∫ x in a..b, y x ^ 2) / m = (l / m) * ∫ x in a..b, y x ^ 2 := by ring
  constructor
  · linarith
  intro hlt
  have hs := hHlt hlt
  rw [hpI] at hs
  linarith

theorem stationary_bound_min {l v width j m r : ℝ}
    (hl : 0 ≤ l) (hv : 0 ≤ v) (hj : 0 ≤ j) (hm : 0 < m) (hr : 0 < r)
    (hcritical : -(l * v) / r ^ 2 + width * (1 - l) + 4 * r * j = 0) :
    areaBound l v width j r ≤ areaBound l v width j m := by
  have hfac : areaBound l v width j m - areaBound l v width j r =
      (m - r) ^ 2 * (2 * j + l * v / (m * r ^ 2)) := by
    unfold areaBound
    have hcrit : width * (1 - l) = l * v / r ^ 2 - 4 * r * j := by
      rw [neg_div] at hcritical
      linarith only [hcritical]
    have e (x : ℝ) : width * x * (1 - l) = x * (width * (1 - l)) := by ring
    rw [e m, e r, hcrit]
    field_simp [hm.ne', hr.ne']
    ring
  have hn : 0 ≤ (m - r) ^ 2 * (2 * j + l * v / (m * r ^ 2)) := by positivity
  linarith

end RevolvedSlab


namespace RevolvedSlab

open Filter Function MeasureTheory Set
open scoped Interval NNReal Topology

noncomputable def shapeSq (l z : ℝ) : ℝ := 1 - z ^ 2 / l

noncomputable def shape (l z : ℝ) : ℝ := Real.sqrt (shapeSq l z)

noncomputable def factor (l z : ℝ) : ℝ := Real.sqrt (2 - 1 / l - z ^ 2)

/-- In the height quadrature, the substitution is (p_ell(u)=1-z^2). -/
noncomputable def speed (l z : ℝ) : ℝ :=
  (1 - z ^ 2) / (l * (shape l z * factor l z))

noncomputable def widthMoment (l : ℝ) : ℝ := ∫ z in (0 : ℝ)..1, speed l z

noncomputable def volumeMoment (l : ℝ) : ℝ := ∫ z in (0 : ℝ)..1, shapeSq l z * speed l z

noncomputable def volumeRatio (l : ℝ) : ℝ := volumeMoment l / widthMoment l ^ 3

theorem shapeSq_bounds {l z : ℝ} (hl : 1 ≤ l) (hz : z ∈ Icc (0 : ℝ) 1) :
    1 - 1 / l ≤ shapeSq l z ∧ shapeSq l z ≤ 1 ∧ 1 - z ^ 2 ≤ shapeSq l z := by
  have hl' : 0 < l := zero_lt_one.trans_le hl
  have hz2 : z ^ 2 ≤ 1 := by nlinarith [mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]
  have ha := div_le_div_of_nonneg_right hz2 hl'.le
  have hb := div_nonneg (sq_nonneg z) hl'.le
  have hc : z ^ 2 / l ≤ z ^ 2 := (div_le_iff₀ hl').2
    (by nlinarith [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hl)])
  unfold shapeSq
  exact ⟨by linarith, by linarith, by linarith⟩

theorem speed_bound {l z : ℝ} (hl : 1 ≤ l) (hz : z ∈ Icc (0 : ℝ) 1) :
    0 ≤ speed l z ∧ speed l z ≤ 1 / l := by
  have hl' : 0 < l := zero_lt_one.trans_le hl
  have hz2 : 0 ≤ 1 - z ^ 2 := by nlinarith [mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]
  have hshape := Real.sqrt_le_sqrt (shapeSq_bounds hl hz).2.2
  have hfac : Real.sqrt (1 - z ^ 2) ≤ factor l z := by
    apply Real.sqrt_le_sqrt
    have h := (div_le_iff₀ hl').2 (by simpa using hl : (1 : ℝ) ≤ 1 * l)
    linarith
  have hprod : 1 - z ^ 2 ≤ shape l z * factor l z := by
    rw [← Real.mul_self_sqrt hz2]
    exact mul_le_mul hshape hfac (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hp0 : 0 ≤ shape l z * factor l z := by unfold shape factor; positivity
  unfold speed
  refine ⟨div_nonneg hz2 (mul_nonneg hl'.le hp0), ?_⟩
  rcases hp0.eq_or_lt with h | h
  · simp [← h, hl'.le]
  · apply (div_le_iff₀ (mul_pos hl' h)).2
    calc
      _ ≤ shape l z * factor l z := hprod
      _ = _ := by field_simp [hl'.ne']

theorem speed_one {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : speed 1 z = 1 := by
  have hz2 : 0 < 1 - z ^ 2 := by nlinarith [mul_pos hz.1 (sub_pos.mpr hz.2)]
  have he : 2 - (1 : ℝ) - z ^ 2 = 1 - z ^ 2 := by ring
  simp only [speed, shape, factor, shapeSq, div_one, one_mul, he,
    Real.mul_self_sqrt hz2.le, div_self hz2.ne']

theorem measurable_speed (l : ℝ) : Measurable (speed l) := by
  unfold speed shape shapeSq factor
  fun_prop

theorem measurable_volumeIntegrand (l : ℝ) : Measurable (fun z => shapeSq l z * speed l z) :=
  (show Measurable (shapeSq l) by unfold shapeSq; fun_prop).mul (measurable_speed l)

theorem moment_integrable {l : ℝ} (hl : 1 ≤ l) :
    IntervalIntegrable (speed l) volume 0 1 ∧
      IntervalIntegrable (fun z => shapeSq l z * speed l z) volume 0 1 := by
  have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have hb : 1 / l ≤ 1 := (div_le_iff₀ (zero_lt_one.trans_le hl)).2 (by simpa using hl)
  have hmem : ∀ᵐ z ∂volume.restrict (Ι (0 : ℝ) 1), z ∈ Icc (0 : ℝ) 1 := by
    apply (ae_restrict_mem measurableSet_uIoc).mono
    rw [uIoc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  constructor <;> apply intervalIntegrable_iff.mpr
  · apply (intervalIntegrable_iff.mp hconst).mono' (measurable_speed l).aestronglyMeasurable
    filter_upwards [hmem] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (speed_bound hl hz).1]
    exact (speed_bound hl hz).2.trans hb
  · apply (intervalIntegrable_iff.mp hconst).mono' (measurable_volumeIntegrand l).aestronglyMeasurable
    filter_upwards [hmem] with z hz
    have h := speed_bound hl hz
    have hU : 0 ≤ shapeSq l z := (by nlinarith [mul_nonneg hz.1 (sub_nonneg.mpr hz.2)] :
      0 ≤ 1 - z ^ 2).trans (shapeSq_bounds hl hz).2.2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hU h.1)]
    exact (mul_le_of_le_one_left h.1 (shapeSq_bounds hl hz).2.1).trans (h.2.trans hb)

theorem moment_one : widthMoment 1 = 1 ∧ volumeMoment 1 = 2 / 3 := by
  have hEq : (fun z => shapeSq 1 z * speed 1 z) =ᵐ[volume.restrict (Ι (0 : ℝ) 1)]
      fun z => 1 - z ^ 2 := by
    rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
    apply (ae_restrict_mem measurableSet_Ioo).mono
    intro z hz
    simp [speed_one hz, shapeSq]
  have hW : (∫ z in (0 : ℝ)..1, speed 1 z) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le zero_le_one]
    intro z hz
    exact speed_one hz
  constructor
  · simpa [widthMoment] using hW
  · unfold volumeMoment
    have hpoly : IntervalIntegrable (fun z : ℝ => z ^ 2) volume 0 1 :=
      (continuous_id.pow 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr_ae_restrict hEq,
      intervalIntegral.integral_sub intervalIntegrable_const hpoly, intervalIntegral.integral_const,
      integral_pow]
    norm_num

theorem speed_parameter_continuous {l z : ℝ} (hl : 1 ≤ l) (hz : z ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun m => speed m z) l := by
  have hl' : 0 < l := zero_lt_one.trans_le hl
  have hz2 : 0 < 1 - z ^ 2 := by nlinarith [mul_pos hz.1 (sub_pos.mpr hz.2)]
  have hDs : 0 < shapeSq l z := hz2.trans_le (shapeSq_bounds hl (Ioo_subset_Icc_self hz)).2.2
  have hDf : 0 < 2 - 1 / l - z ^ 2 := by
    have h := (div_le_iff₀ hl').2 (by simpa using hl : (1 : ℝ) ≤ 1 * l)
    linarith
  have h1 : ContinuousAt (fun m => shapeSq m z) l := by
    unfold shapeSq
    exact continuousAt_const.sub (continuousAt_const.div continuousAt_id hl'.ne')
  have h2 : ContinuousAt (fun m => 2 - 1 / m - z ^ 2) l :=
    (continuousAt_const.sub (continuousAt_const.div continuousAt_id hl'.ne')).sub continuousAt_const
  apply continuousAt_const.div (continuousAt_id.mul (h1.sqrt.mul h2.sqrt))
  exact mul_ne_zero hl'.ne' (mul_ne_zero (Real.sqrt_pos.2 hDs).ne' (Real.sqrt_pos.2 hDf).ne')

theorem moments_continuous : ContinuousOn widthMoment (Ici 1) ∧ ContinuousOn volumeMoment (Ici 1) := by
  have hmono {l : ℝ} (hl : l ∈ Ici (1 : ℝ)) :
      ∀ᵐ z ∂volume, z ∈ Ι (0 : ℝ) 1 →
        ‖speed l z‖ ≤ (1 : ℝ) ∧ ‖shapeSq l z * speed l z‖ ≤ (1 : ℝ) := by
    filter_upwards with z hz
    rw [uIoc_of_le zero_le_one] at hz
    have hz' := Ioc_subset_Icc_self hz
    have h := speed_bound hl hz'
    have hnon : 0 ≤ shapeSq l z := (by nlinarith [mul_nonneg hz'.1 (sub_nonneg.mpr hz'.2)] :
      0 ≤ 1 - z ^ 2).trans (shapeSq_bounds hl hz').2.2
    have hle : 1 / l ≤ 1 := (div_le_iff₀ (zero_lt_one.trans_le hl)).2 (by simpa using hl)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h.1, abs_of_nonneg (mul_nonneg hnon h.1)]
    exact ⟨h.2.trans hle, (mul_le_of_le_one_left h.1 (shapeSq_bounds hl hz').2.1).trans (h.2.trans hle)⟩
  have hcont {l : ℝ} (hl : l ∈ Ici (1 : ℝ)) :
      ∀ᵐ z ∂volume, z ∈ Ι (0 : ℝ) 1 →
        ContinuousWithinAt (fun m => speed m z) (Ici 1) l ∧
        ContinuousWithinAt (fun m => shapeSq m z * speed m z) (Ici 1) l := by
    have he : ∀ᵐ z : ℝ ∂volume, z ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [he] with z hz1 hz
    rw [uIoc_of_le zero_le_one] at hz
    have hzI : z ∈ Ioo (0 : ℝ) 1 := ⟨hz.1, lt_of_le_of_ne hz.2 hz1⟩
    have hd := speed_parameter_continuous hl hzI
    have hc : ContinuousAt (fun m => shapeSq m z) l :=
      continuousAt_const.sub (continuousAt_const.div continuousAt_id (zero_lt_one.trans_le hl).ne')
    exact ⟨hd.continuousWithinAt, (hc.mul hd).continuousWithinAt⟩
  constructor <;> intro l hl
  · apply intervalIntegral.continuousWithinAt_of_dominated_interval (μ := volume)
      (bound := fun _ => 1)
    · exact Eventually.of_forall fun m => (measurable_speed m).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with m hm using (hmono hm).mono (fun z h hz => (h hz).1)
    · exact intervalIntegrable_const
    · exact (hcont hl).mono (fun z h hz => (h hz).1)
  · apply intervalIntegral.continuousWithinAt_of_dominated_interval (μ := volume)
      (bound := fun _ => 1)
    · exact Eventually.of_forall fun m => (measurable_volumeIntegrand m).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with m hm using (hmono hm).mono (fun z h hz => (h hz).2)
    · exact intervalIntegrable_const
    · exact (hcont hl).mono (fun z h hz => (h hz).2)

theorem speed_continuousOn {l : ℝ} (hl : 1 < l) : ContinuousOn (speed l) (Icc 0 1) := by
  have hcoef : 0 < 1 - 1 / l := sub_pos.mpr ((div_lt_iff₀ (zero_lt_one.trans hl)).2 (by simpa using hl))
  apply continuousOn_of_forall_continuousAt
  intro z hz
  have h1 : Continuous (shape l) := by unfold shape shapeSq; fun_prop
  have h2 : Continuous (factor l) := by unfold factor; fun_prop
  have h3 : Continuous (fun z : ℝ => 1 - z ^ 2) := by fun_prop
  have hd : 0 < shape l z * factor l z := by
    apply mul_pos
    · exact Real.sqrt_pos.2 (hcoef.trans_le (shapeSq_bounds hl.le hz).1)
    · apply Real.sqrt_pos.2
      nlinarith [mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]
  exact h3.continuousAt.div (continuousAt_const.mul (h1.mul h2).continuousAt)
    (mul_ne_zero (zero_lt_one.trans hl).ne' hd.ne')

theorem widthMoment_pos {l : ℝ} (hl : 1 ≤ l) : 0 < widthMoment l := by
  rcases hl.eq_or_lt with h | h
  · rw [← h, moment_one.1]
    norm_num
  apply intervalIntegral.integral_pos zero_lt_one (speed_continuousOn h)
    (fun z hz => (speed_bound hl (Ioc_subset_Icc_self hz)).1)
  refine ⟨0, by simp, ?_⟩
  unfold speed shape shapeSq factor
  have hcoef : 0 < 1 - 1 / l := sub_pos.mpr ((div_lt_iff₀ (zero_lt_one.trans h)).2 (by simpa using h))
  simp only [ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_div, sub_zero, Real.sqrt_one, one_mul]
  exact div_pos zero_lt_one (mul_pos (zero_lt_one.trans h) (Real.sqrt_pos.2 (by linarith)))

theorem widthMoment_le {l : ℝ} (hl : 1 ≤ l) : widthMoment l ≤ 1 / l := by
  have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (moment_integrable hl).1 (intervalIntegrable_const (c := 1 / l))
    (fun z hz => (speed_bound hl hz).2)
  simpa [widthMoment] using h

theorem volumeMoment_ge {l : ℝ} (hl : 1 ≤ l) :
    (1 - 1 / l) * widthMoment l ≤ volumeMoment l := by
  unfold widthMoment volumeMoment
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on zero_le_one ((moment_integrable hl).1.const_mul _)
    (moment_integrable hl).2 fun z hz =>
      mul_le_mul_of_nonneg_right (shapeSq_bounds hl hz).1 (speed_bound hl hz).1

theorem volumeRatio_ge {l : ℝ} (hl : 1 ≤ l) : (1 - 1 / l) * l ^ 2 ≤ volumeRatio l := by
  have hl' : 0 < l := zero_lt_one.trans_le hl
  have hW : 0 < widthMoment l := widthMoment_pos hl
  have hWl : widthMoment l * l ≤ 1 := (le_div_iff₀ hl').1 (widthMoment_le hl)
  have hsq : l ^ 2 * widthMoment l ^ 2 ≤ 1 := by
    rw [← mul_pow]; apply (sq_le_one_iff_abs_le_one _).2
    rw [abs_of_nonneg (mul_nonneg hl'.le hW.le), mul_comm]
    exact hWl
  have hc : 0 ≤ 1 - 1 / l := sub_nonneg.mpr ((div_le_iff₀ hl').2 (by simpa using hl))
  calc
    _ ≤ (1 - 1 / l) / widthMoment l ^ 2 := by
      apply (le_div_iff₀ (pow_pos hW 2)).2
      nlinarith only [mul_le_mul_of_nonneg_left hsq hc]
    _ = ((1 - 1 / l) * widthMoment l) / widthMoment l ^ 3 := by field_simp [hW.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (volumeMoment_ge hl) (pow_nonneg hW.le 3)

theorem exists_parameter {w : ℝ} (hw : 2 / 3 < w) :
    ∃ l : ℝ, 1 < l ∧ volumeRatio l = w := by
  have h1 : volumeRatio 1 = 2 / 3 := by simp [volumeRatio, moment_one]
  let l₁ := 2 + w
  have hl₁ : 2 ≤ l₁ := by dsimp [l₁]; linarith
  have hl₁' : 1 ≤ l₁ := by linarith
  have hlarge : w ≤ volumeRatio l₁ := by
    apply le_trans _ (volumeRatio_ge hl₁')
    have hpos : 0 < l₁ := by linarith
    have hcalc : (1 - 1 / l₁) * l₁ ^ 2 = l₁ * (l₁ - 1) := by
      field_simp [hpos.ne']
    rw [hcalc]
    have h := mul_nonneg hpos.le (show 0 ≤ l₁ - 2 by linarith)
    dsimp [l₁] at *
    nlinarith
  have hcont : ContinuousOn volumeRatio (Icc 1 l₁) :=
    (moments_continuous.2.div (moments_continuous.1.pow 3)
      (fun l hl => (pow_pos (widthMoment_pos hl) 3).ne')).mono (fun _ h => h.1)
  obtain ⟨l, hl, hv⟩ := intermediate_value_Icc hl₁' hcont ⟨h1 ▸ hw.le, hlarge⟩
  refine ⟨l, lt_of_le_of_ne hl.1 ?_, hv⟩
  intro he
  rw [← he, h1] at hv
  linarith

end RevolvedSlab


namespace RevolvedSlab

open Filter Function MeasureTheory Set
open scoped Interval NNReal Topology

theorem continuous_shape (l : ℝ) : Continuous (shape l) := by
  unfold shape shapeSq
  fun_prop

theorem continuous_factor (l : ℝ) : Continuous (factor l) := by
  unfold factor
  fun_prop

theorem radicands_pos {l z : ℝ} (hl : 1 < l) (hz : z ∈ Icc (0 : ℝ) 1) :
    0 < shapeSq l z ∧ 0 < 2 - 1 / l - z ^ 2 := by
  have hl' := zero_lt_one.trans hl
  have hdiv : 1 / l < 1 := (div_lt_iff₀ hl').2 (by simpa using hl)
  have hz2 : z ^ 2 ≤ 1 := by nlinarith [mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]
  exact ⟨(sub_pos.mpr hdiv).trans_le (shapeSq_bounds hl.le hz).1, by linarith⟩

theorem shape_derivative {l z : ℝ} (hl : 1 < l) (hz : z ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (shape l) (-z / (l * shape l z)) z := by
  have hd := (((hasDerivAt_id z).pow 2).div_const l).const_sub 1
  have hn := radicands_pos hl hz
  apply (hd.sqrt hn.1.ne').congr_deriv
  have hS : Real.sqrt (1 - z ^ 2 / l) ≠ 0 := (Real.sqrt_pos.2 hn.1).ne'
  dsimp [shape, shapeSq]
  field_simp [hS, (zero_lt_one.trans hl).ne']

theorem factor_derivative {l z : ℝ} (hl : 1 < l) (hz : z ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (factor l) (-z / factor l z) z := by
  have hd := ((hasDerivAt_id z).pow 2).const_sub (2 - 1 / l)
  have hn := (radicands_pos hl hz).2
  apply (hd.sqrt hn.ne').congr_deriv
  have ht := (Real.sqrt_pos.2 hn).ne'
  dsimp [factor]
  field_simp [ht]

theorem normal_coordinates {l z : ℝ} (hl : 1 < l) (hz : z ∈ Icc (0 : ℝ) 1) :
    horizontal l (shape l z) = 1 - z ^ 2 ∧ vertical l (shape l z) = z * factor l z := by
  have hL : l ≠ 0 := (zero_lt_one.trans hl).ne'
  have hsq : shape l z ^ 2 = shapeSq l z := Real.sq_sqrt (radicands_pos hl hz).1.le
  have hnum : 0 ≤ 1 - z ^ 2 := by nlinarith [mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]
  have hp : horizontal l (shape l z) = 1 - z ^ 2 := by
    unfold horizontal
    rw [hsq]
    have he : 1 - l + l * shapeSq l z = 1 - z ^ 2 := by
      unfold shapeSq
      field_simp [hL]
      ring
    rw [he, max_eq_left hnum]
  refine ⟨hp, ?_⟩
  have hq : shapeSq l z - (1 - z ^ 2) ^ 2 = (z * factor l z) ^ 2 := by
    rw [mul_pow, show factor l z ^ 2 = 2 - 1 / l - z ^ 2 from
      Real.sq_sqrt (radicands_pos hl hz).2.le]
    unfold shapeSq
    ring
  unfold vertical
  have hnon : 0 ≤ z * factor l z := mul_nonneg hz.1 (Real.sqrt_nonneg _)
  rw [hp, hsq, hq, Real.sqrt_sq hnon]

noncomputable def transformedVertical (l z : ℝ) : ℝ :=
  z ^ 2 * factor l z / (l * shape l z)

theorem transformedVertical_continuous {l : ℝ} (hl : 1 < l) :
    ContinuousOn (transformedVertical l) (Icc 0 1) := by
  have h1 : Continuous (fun z : ℝ => z ^ 2 * factor l z) :=
    (continuous_id.pow 2).mul (continuous_factor l)
  exact h1.continuousOn.div
    (continuous_const.mul (continuous_shape l)).continuousOn fun z hz =>
      mul_ne_zero (zero_lt_one.trans hl).ne' (Real.sqrt_pos.2 (radicands_pos hl hz).1).ne'

theorem moment_split {l : ℝ} (hl : 1 < l) :
    calibrationMoment l = (1 - 1 / l) / 2 + ∫ z in (0 : ℝ)..1, transformedVertical l z := by
  let beta := shape l 1
  have hl' := zero_lt_one.trans hl
  have hb : beta ^ 2 = 1 - 1 / l := by
    unfold beta shape
    rw [Real.sq_sqrt (radicands_pos hl (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)).1.le]
    norm_num [shapeSq]
  have hb0 : 0 ≤ beta := Real.sqrt_nonneg _
  have hb1 : beta ≤ 1 := by
    have hdiv : 0 ≤ 1 / l := by positivity
    nlinarith
  have hez : (∫ u in (0 : ℝ)..beta, vertical l u) = (1 - 1 / l) / 2 := by
    calc
      _ = ∫ u in (0 : ℝ)..beta, u := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hb0] at hu
        have hsq : u ^ 2 ≤ beta ^ 2 := by nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]
        rw [hb] at hsq
        have hp : 1 - l + l * u ^ 2 ≤ 0 := by
          have h := mul_le_mul_of_nonneg_left hsq hl'.le
          have he : l * (1 - 1 / l) = l - 1 := by field_simp [hl'.ne']
          rw [he] at h
          linarith
        unfold vertical horizontal
        simp [max_eq_right hp, Real.sqrt_sq hu.1]
      _ = _ := by
        rw [integral_id]
        simp [hb]
  have he1 : shape l 0 = 1 := by simp [shape, shapeSq]
  have hc : ContinuousOn (fun z => -z / (l * shape l z)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuous_id.neg.continuousOn.div
      (continuous_const.mul (continuous_shape l)).continuousOn fun z hz =>
        mul_ne_zero hl'.ne' (Real.sqrt_pos.2 (radicands_pos hl hz).1).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
    (fun z hz => shape_derivative hl (by rwa [← uIcc_of_le zero_le_one]))
    hc (continuous_vertical l)
  have hEq : (∫ z in (0 : ℝ)..1, (vertical l ∘ shape l) z * (-z / (l * shape l z))) =
      -(∫ z in (0 : ℝ)..1, transformedVertical l z) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le zero_le_one] at hz
    change vertical l (shape l z) * (-z / (l * shape l z)) =
      -(z ^ 2 * factor l z / (l * shape l z))
    rw [(normal_coordinates hl hz).2]
    ring
  rw [hEq, he1] at hsub
  change _ = ∫ x in (1 : ℝ)..beta, vertical l x at hsub
  rw [intervalIntegral.integral_symm beta 1] at hsub
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_vertical l).intervalIntegrable 0 beta (μ := volume))
    ((continuous_vertical l).intervalIntegrable beta 1)
  unfold calibrationMoment
  linarith

theorem calibration_moment_identity {l : ℝ} (hl : 1 < l) :
    2 * calibrationMoment l = l * volumeMoment l + (l - 1) * widthMoment l := by
  let F (z : ℝ) := shape l z * z * factor l z
  let G (z : ℝ) := (l * shapeSq l z + (l - 1)) * speed l z - 2 * transformedVertical l z
  have hF (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : HasDerivAt F (G z) z := by
    have h1 := shape_derivative hl hz
    have h2 := factor_derivative hl hz
    apply ((h1.mul (hasDerivAt_id z)).mul h2).congr_deriv
    simp only [G, speed, transformedVertical, Pi.mul_apply, id_eq, mul_one]
    have hU : shape l z ^ 2 = shapeSq l z := Real.sq_sqrt (radicands_pos hl hz).1.le
    have hV : factor l z ^ 2 = 2 - 1 / l - z ^ 2 := Real.sq_sqrt (radicands_pos hl hz).2.le
    have hl0 := (zero_lt_one.trans hl).ne'
    have hU0 : shape l z ≠ 0 := (Real.sqrt_pos.2 (radicands_pos hl hz).1).ne'
    have hV0 : factor l z ≠ 0 := (Real.sqrt_pos.2 (radicands_pos hl hz).2).ne'
    field_simp [hl0, hU0, hV0]
    ring_nf
    rw [hU, hV]
    unfold shapeSq
    field_simp [hl0]
    ring
  have hGc : ContinuousOn G (Icc (0 : ℝ) 1) := by
    have hU : Continuous (shapeSq l) := by unfold shapeSq; fun_prop
    exact (((continuous_const.mul hU).add continuous_const).continuousOn.mul
      (speed_continuousOn hl)).sub
      (continuousOn_const.mul (transformedVertical_continuous hl))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun z hz => hF z (by rwa [← uIcc_of_le zero_le_one]))
    (hGc.intervalIntegrable_of_Icc zero_le_one)
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = 1 - 1 / l := by
    unfold F shape shapeSq factor
    have he : 2 - 1 / l - (1 : ℝ) ^ 2 = 1 - 1 / l := by ring
    rw [he]
    simp only [one_pow, mul_one]
    apply Real.mul_self_sqrt
    exact sub_nonneg.mpr ((div_le_iff₀ (zero_lt_one.trans hl)).2 (by simpa using hl.le))
  rw [hF0, hF1, sub_zero] at hFTC
  have hGint : (∫ z in (0 : ℝ)..1, G z) = l * volumeMoment l + (l - 1) * widthMoment l -
      2 * ∫ z in (0 : ℝ)..1, transformedVertical l z := by
    have hV := ((moment_integrable hl.le).2).const_mul l
    have hW := ((moment_integrable hl.le).1).const_mul (l - 1)
    have hZ := ((transformedVertical_continuous hl).intervalIntegrable_of_Icc (μ := volume)
      zero_le_one).const_mul 2
    have he : G = fun z => l * (shapeSq l z * speed l z) + (l - 1) * speed l z -
        2 * transformedVertical l z := by funext z; unfold G; ring
    rw [he, intervalIntegral.integral_sub (hV.add hW) hZ, intervalIntegral.integral_add hV hW]
    simp only [intervalIntegral.integral_const_mul, volumeMoment, widthMoment]
  rw [hGint] at hFTC
  rw [moment_split hl]
  linarith

end RevolvedSlab


namespace RevolvedSlab

open Filter Function MeasureTheory Set
open scoped Interval NNReal Topology

/-- The volume omits the factor (pi). The area omits the factor (2pi). -/
def Admissible (a v : ℝ) (y : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval y (-a) a ∧ y (-a) = 0 ∧ y a = 0 ∧
    (∀ x ∈ Icc (-a) a, 0 ≤ y x) ∧ (∫ x in -a..a, y x ^ 2) = v

noncomputable def slabArea (a : ℝ) (y : ℝ → ℝ) : ℝ :=
  ∫ x in -a..a, normalizedArea y x

theorem exists_positive_peak {a v : ℝ} {y : ℝ → ℝ} (ha : 0 < a) (hv : 0 < v)
    (hy : Admissible a v y) :
    ∃ c ∈ Icc (-a) a, ∃ m > 0, y c = m ∧ MapsTo y (Icc (-a) a) (Icc 0 m) := by
  have hab : -a ≤ a := by linarith
  have hyc : ContinuousOn y (Icc (-a) a) := by simpa [uIcc_of_le hab] using hy.1.continuousOn
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-a) a).Nonempty from ⟨-a, le_rfl, hab⟩) hyc
  have hm : 0 < y c := by
    by_contra! h
    have hzero : (∫ x in -a..a, y x ^ 2) = 0 := by
      calc
        _ = ∫ _ in -a..a, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [uIcc_of_le hab] at hx
          have hxy : y x ≤ y c := hmax hx
          have he : y x = 0 := le_antisymm (hxy.trans h) (hy.2.2.2.1 x hx)
          simp [he]
        _ = 0 := intervalIntegral.integral_zero
    rw [hy.2.2.2.2] at hzero
    exact hv.ne' hzero
  exact ⟨c, hc, y c, hm, rfl, fun x hx => ⟨hy.2.2.2.1 x hx, hmax hx⟩⟩

theorem calibration_moment_one : calibrationMoment 1 = 1 / 3 := by
  let F (z : ℝ) := -(1 - z ^ 2) ^ (3 / 2 : ℝ) / 3
  have hd (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : HasDerivAt F (vertical 1 z) z := by
    have hsq : 0 ≤ 1 - z ^ 2 := by nlinarith [mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]
    have hbase := (((hasDerivAt_id z).pow 2).const_sub 1).rpow_const
      (p := 3 / 2) (Or.inr (by norm_num))
    have hp : horizontal 1 z = z ^ 2 := by simp [horizontal, max_eq_left (sq_nonneg z)]
    have hv : vertical 1 z = z * Real.sqrt (1 - z ^ 2) := by
      unfold vertical
      rw [hp, show z ^ 2 - (z ^ 2) ^ 2 = z ^ 2 * (1 - z ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg z), Real.sqrt_sq hz.1]
    apply (hbase.neg.div_const 3).congr_deriv
    rw [hv, Real.sqrt_eq_rpow]
    simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun z hz => hd z (by rwa [← uIcc_of_le zero_le_one]))
    ((continuous_vertical 1).intervalIntegrable _ _)
  have h0 : F 0 = -1 / 3 := by simp [F]
  have h1 : F 1 = 0 := by
    norm_num [F, Real.zero_rpow (show (3 : ℝ) / 2 ≠ 0 by norm_num)]
  rw [h0, h1] at hi
  unfold calibrationMoment
  linarith

theorem area_ge_spherical {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {y : ℝ → ℝ} (hy : Admissible a (4 * r ^ 3 / 3) y) :
    2 * r ^ 2 ≤ slabArea a y := by
  have hv : 0 < 4 * r ^ 3 / 3 := by positivity
  obtain ⟨c, hc, m, hm, hmc, hmap⟩ := exists_positive_peak ha hv hy
  have hbound := (sharp_area_lower hc hm le_rfl hy.1 hmap hy.2.1 hy.2.2.1 hmc).1
  rw [hy.2.2.2.2, calibration_moment_one] at hbound
  have h := stationary_bound_min (l := 1) (v := 4 * r ^ 3 / 3) (width := a - -a)
    (j := 1 / 3) zero_le_one hv.le (by norm_num) hm hr (by field_simp [hr.ne']; ring)
  have he : areaBound 1 (4 * r ^ 3 / 3) (a - -a) (1 / 3) r = 2 * r ^ 2 := by
    unfold areaBound
    field_simp [hr.ne']
    ring
  rw [he] at h
  exact h.trans hbound

theorem exists_high_volume_certificate {a v : ℝ} (ha : 0 < a) (hv : 4 * a ^ 3 / 3 < v) :
    ∃ l r : ℝ, 1 < l ∧ 0 < r ∧ a = r * widthMoment l ∧ v = 2 * r ^ 3 * volumeMoment l ∧
      ∀ y, Admissible a v y →
        areaBound l v (2 * a) (calibrationMoment l) r < slabArea a y := by
  have hav : 0 < 2 * a ^ 3 := by positivity
  have hratio : 2 / 3 < v / (2 * a ^ 3) := by
    apply (lt_div_iff₀ hav).2
    linarith
  obtain ⟨l, hl, hrange⟩ := exists_parameter hratio
  have hW : 0 < widthMoment l := widthMoment_pos hl.le
  let r := a / widthMoment l
  have hr : 0 < r := div_pos ha hW
  have heW : a = r * widthMoment l := by dsimp [r]; field_simp [hW.ne']
  have heV : v = 2 * r ^ 3 * volumeMoment l := by
    unfold volumeRatio at hrange
    have he := (div_eq_div_iff (pow_ne_zero 3 hW.ne') hav.ne').1 hrange
    dsimp [r]
    field_simp [hW.ne']
    linear_combination -he
  have hJ : 0 ≤ calibrationMoment l :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => Real.sqrt_nonneg _)
  have hj := calibration_moment_identity hl
  have hcrit : -(l * v) / r ^ 2 + (2 * a) * (1 - l) + 4 * r * calibrationMoment l = 0 := by
    calc
      _ = 2 * r * (-l * volumeMoment l + widthMoment l * (1 - l) +
          2 * calibrationMoment l) := by
        rw [heV, heW]
        field_simp [hr.ne']
        ring
      _ = 0 := by
        have he : -l * volumeMoment l + widthMoment l * (1 - l) +
            2 * calibrationMoment l = 0 := by linear_combination hj
        rw [he, mul_zero]
  refine ⟨l, r, hl, hr, heW, heV, ?_⟩
  intro y hy
  have hv0 : 0 < v := lt_trans (by positivity) hv
  obtain ⟨c, hc, m, hm, hmc, hmap⟩ := exists_positive_peak ha hv0 hy
  have hbound := (sharp_area_lower hc hm hl.le hy.1 hmap hy.2.1 hy.2.2.1 hmc).2 hl
  rw [hy.2.2.2.2, show a - -a = 2 * a by ring] at hbound
  exact (stationary_bound_min (zero_lt_one.trans hl).le hv0.le hJ hm hr hcrit).trans_lt hbound

end RevolvedSlab


namespace RevolvedSlab

open Filter Function MeasureTheory Set
open scoped Interval NNReal Topology

/-- A continuous inverse-coordinate density bounded away from zero gives a
strictly increasing coordinate on the entire real line. -/
theorem exists_integral_orderIso {Q : ℝ → ℝ} {d : ℝ}
    (hQ : Continuous Q) (hd : 0 < d) (hpos : ∀ x, d ≤ Q x) :
    ∃ e : ℝ ≃o ℝ, ∀ x, e x = ∫ t in (0 : ℝ)..x, Q t := by
  let F (x : ℝ) := ∫ t in (0 : ℝ)..x, Q t
  have hD (x : ℝ) : HasDerivAt F (Q x) x :=
    intervalIntegral.integral_hasDerivAt_right (hQ.intervalIntegrable _ _)
      hQ.stronglyMeasurable.stronglyMeasurableAtFilter hQ.continuousAt
  have hC : Continuous F := continuous_iff_continuousAt.2 fun x => (hD x).continuousAt
  have hdist {x y : ℝ} (hxy : x ≤ y) : (y - x) * d ≤ F y - F x := by
    have h := intervalIntegral.integral_mono (μ := volume) hxy
      (intervalIntegrable_const (c := d))
      (hQ.intervalIntegrable _ _) hpos
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    have hsum := intervalIntegral.integral_add_adjacent_intervals
      (hQ.intervalIntegrable 0 x (μ := volume)) (hQ.intervalIntegrable x y)
    change F x + (∫ t in x..y, Q t) = F y at hsum
    linarith
  have hm : StrictMono F := by
    intro x y hxy
    exact sub_pos.mp ((mul_pos (sub_pos.mpr hxy) hd).trans_le (hdist hxy.le))
  have hzero : F 0 = 0 := by simp [F]
  have hs : Surjective F := by
    intro w
    let m := (|w| + 1) / d
    have hm' : 0 < m := by dsimp [m]; positivity
    have hmD : m * d = |w| + 1 := by dsimp [m]; field_simp [hd.ne']
    have hleft := hdist (x := -m) (y := 0) (by linarith)
    have hright := hdist (x := 0) (y := m) hm'.le
    rw [hzero] at hleft hright
    have hw : w ∈ Icc (F (-m)) (F m) := by
      rw [sub_neg_eq_add, zero_add, hmD] at hleft
      rw [sub_zero, hmD] at hright
      exact ⟨by linarith [neg_abs_le w], by linarith [le_abs_self w]⟩
    obtain ⟨z, _, hz⟩ :=
      intermediate_value_Icc (show -m ≤ m by linarith) hC.continuousOn hw
    exact ⟨z, hz⟩
  exact ⟨hm.orderIsoOfSurjective F hs, fun _ => rfl⟩

theorem parametric_profile {a b : ℝ} {e : ℝ ≃o ℝ} {Y D Q : ℝ → ℝ}
    (hab : a < b) (hD : ContinuousOn D (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (hY : ∀ z ∈ Icc a b, HasDerivAt Y (D z) z)
    (he : ∀ z ∈ Icc a b, HasDerivAt e (Q z) z)
    (hQpos : ∀ z ∈ Icc a b, 0 < Q z) :
    let y : ℝ → ℝ := Y ∘ e.symm
    ContDiffOn ℝ 1 y (Icc (e a) (e b)) ∧
      (∫ x in e a..e b, normalizedArea y x) =
        (∫ z in a..b, Y z * Real.sqrt (Q z ^ 2 + D z ^ 2)) ∧
      (∫ x in e a..e b, y x ^ 2) = ∫ z in a..b, Y z ^ 2 * Q z := by
  let y : ℝ → ℝ := Y ∘ e.symm
  let g (x : ℝ) := D (e.symm x) / Q (e.symm x)
  have hab' : e a < e b := e.strictMono hab
  have hmaps : MapsTo e.symm (Icc (e a) (e b)) (Icc a b) := by
    intro x hx
    exact ⟨by simpa using e.symm.monotone hx.1, by simpa using e.symm.monotone hx.2⟩
  have hmaps' : MapsTo e (Icc a b) (Icc (e a) (e b)) :=
    fun _ hz => ⟨e.monotone hz.1, e.monotone hz.2⟩
  have hyD (x : ℝ) (hx : x ∈ Icc (e a) (e b)) : HasDerivAt y (g x) x := by
    have h := (he _ (hmaps hx)).of_local_left_inverse e.symm.continuous.continuousAt
      (hQpos _ (hmaps hx)).ne' (Eventually.of_forall e.apply_symm_apply)
    simpa [y, g, div_eq_mul_inv] using (hY _ (hmaps hx)).comp x h
  have hg : ContinuousOn g (Icc (e a) (e b)) :=
    (hD.div hQ (fun z hz => (hQpos z hz).ne')).comp e.symm.continuous.continuousOn hmaps
  have hyc : ContinuousOn y (Icc (e a) (e b)) :=
    continuousOn_of_forall_continuousAt fun z hz => (hyD z hz).continuousAt
  have hg' : ContinuousOn (deriv y) (Icc (e a) (e b)) :=
    hg.congr fun x hx => (hyD x hx).deriv
  have hyC : ContDiffOn ℝ 1 y (Icc (e a) (e b)) := by
    refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab')).2
      ⟨fun x hx => (hyD x hx).differentiableAt.differentiableWithinAt, ?_⟩
    apply hg.congr
    intro x hx
    exact (hyD x hx).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hab') x hx)
  have hI : e '' (uIcc a b) = Icc (e a) (e b) := by rw [uIcc_of_le hab.le, e.image_Icc]
  have he' (z : ℝ) (hz : z ∈ uIcc a b) : HasDerivAt e (Q z) z :=
    he z (by rwa [← uIcc_of_le hab.le])
  have hQc : ContinuousOn Q (uIcc a b) := by simpa [uIcc_of_le hab.le] using hQ
  have hAreaC : ContinuousOn (normalizedArea y) (e '' (uIcc a b)) := by
    rw [hI]
    exact hyc.mul ((continuousOn_const.add (hg'.pow 2)).sqrt)
  have hVolumeC : ContinuousOn (fun x => y x ^ 2) (e '' (uIcc a b)) := by
    rw [hI]
    exact hyc.pow 2
  have hA := intervalIntegral.integral_comp_mul_deriv' he' hQc hAreaC
  have hV := intervalIntegral.integral_comp_mul_deriv' he' hQc hVolumeC
  refine ⟨hyC, ?_, ?_⟩
  · rw [← hA]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hab.le] at hz
    have hdz : deriv y (e z) = D z / Q z := by
      simpa [g] using (hyD (e z) (hmaps' hz)).deriv
    have hey : y (e z) = Y z := by simp [y]
    have hq := hQpos z hz
    have hrad : Real.sqrt (1 + (D z / Q z) ^ 2) * Q z =
        Real.sqrt (Q z ^ 2 + D z ^ 2) := by
      calc
        _ = Real.sqrt (1 + (D z / Q z) ^ 2) * Real.sqrt (Q z ^ 2) := by rw [Real.sqrt_sq hq.le]
        _ = _ := ?_
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 1 + (D z / Q z) ^ 2)]
      congr 1
      field_simp [hq.ne']
    change normalizedArea y (e z) * Q z = Y z * Real.sqrt (Q z ^ 2 + D z ^ 2)
    unfold normalizedArea
    rw [hdz, hey, mul_assoc, hrad]
  · rw [← hV]
    apply intervalIntegral.integral_congr
    intro z _
    simp [y]

theorem mirrored_profile {a : ℝ} {w : ℝ → ℝ} (ha : 0 < a)
    (hw : ContDiffOn ℝ 1 w (Icc 0 a)) :
    let y (x : ℝ) := w (a - |x|)
    AbsolutelyContinuousOnInterval y (-a) a ∧
      slabArea a y = 2 * ∫ x in (0 : ℝ)..a, normalizedArea w x ∧
      (∫ x in -a..a, y x ^ 2) = 2 * ∫ x in (0 : ℝ)..a, w x ^ 2 := by
  let y (x : ℝ) := w (a - |x|)
  have hna : -a ≤ a := by linarith
  have hmap (x : ℝ) (hx : x ∈ Icc (-a) a) : a - |x| ∈ Icc 0 a :=
    ⟨sub_nonneg.mpr (abs_le.mpr hx), sub_le_self _ (abs_nonneg _)⟩
  obtain ⟨K, hL⟩ := hw.exists_lipschitzOnWith (by decide) (convex_Icc 0 a) isCompact_Icc
  have hYL : LipschitzOnWith K y (uIcc (-a) a) := by
    rw [uIcc_of_le hna]
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx z hz
    have hb : dist (a - |x|) (a - |z|) ≤ dist x z := by
      rw [Real.dist_eq, Real.dist_eq, show a - |x| - (a - |z|) = |z| - |x| by ring]
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (abs_sub_comm z x)
    exact (hL.dist_le_mul _ (hmap x hx) _ (hmap z hz)).trans
      (mul_le_mul_of_nonneg_left hb K.coe_nonneg)
  have hY := hYL.absolutelyContinuousOnInterval
  have hYc := hY.continuousOn
  have hSub₁ : uIcc (-a) 0 ⊆ uIcc (-a) a := by
    rw [uIcc_of_le (by linarith : -a ≤ 0), uIcc_of_le hna]
    exact Icc_subset_Icc le_rfl ha.le
  have hSub₂ : uIcc 0 a ⊆ uIcc (-a) a := by
    rw [uIcc_of_le ha.le, uIcc_of_le hna]
    exact Icc_subset_Icc (by linarith) le_rfl
  have hOn₁ (x : ℝ) (hx : x < 0) : y x = w (a + x) := by simp [y, abs_of_neg hx]
  have hOn₂ (x : ℝ) (hx : 0 < x) : y x = w (a - x) := by simp [y, abs_of_pos hx]
  have hDerivative₁ (x : ℝ) (hx : x < 0) : deriv y x = deriv w (a + x) := by
    have hh : y =ᶠ[𝓝 x] fun z => w (a + z) := by
      filter_upwards [Iio_mem_nhds hx] with z hz using hOn₁ z hz
    rw [hh.deriv_eq, deriv_comp_const_add]
  have hDerivative₂ (x : ℝ) (hx : 0 < x) : deriv y x = -deriv w (a - x) := by
    have hh : y =ᶠ[𝓝 x] fun z => w (a - z) := by
      filter_upwards [Ioi_mem_nhds hx] with z hz using hOn₂ z hz
    rw [hh.deriv_eq, deriv_comp_const_sub]
  have hArea₁ : (∫ x in -a..0, normalizedArea y x) =
      ∫ x in 0..a, normalizedArea w x := by
    calc
      _ = ∫ x in -a..0, normalizedArea w (a + x) := by
        apply intervalIntegral.integral_congr_uIoo
        rw [uIoo_of_le (by linarith : -a ≤ 0)]
        intro x hx
        simp [normalizedArea, hOn₁ x hx.2, hDerivative₁ x hx.2]
      _ = _ := by rw [intervalIntegral.integral_comp_add_left]; simp
  have hArea₂ : (∫ x in 0..a, normalizedArea y x) =
      ∫ x in 0..a, normalizedArea w x := by
    calc
      _ = ∫ x in 0..a, normalizedArea w (a - x) := by
        apply intervalIntegral.integral_congr_uIoo
        rw [uIoo_of_le ha.le]
        intro x hx
        simp [normalizedArea, hOn₂ x hx.1, hDerivative₂ x hx.1]
      _ = _ := by rw [intervalIntegral.integral_comp_sub_left]; simp
  have hVolume₁ : (∫ x in -a..0, y x ^ 2) = ∫ x in 0..a, w x ^ 2 := by
    calc
      _ = ∫ x in -a..0, w (a + x) ^ 2 := by
        apply intervalIntegral.integral_congr_uIoo
        rw [uIoo_of_le (by linarith : -a ≤ 0)]
        intro x hx
        exact congrArg (fun t : ℝ => t ^ 2) (hOn₁ x hx.2)
      _ = _ := by
        have h := intervalIntegral.integral_comp_add_left (fun x => w x ^ 2)
          (a := -a) (b := 0) a
        simpa using h
  have hVolume₂ : (∫ x in 0..a, y x ^ 2) = ∫ x in 0..a, w x ^ 2 := by
    calc
      _ = ∫ x in 0..a, w (a - x) ^ 2 := by
        apply intervalIntegral.integral_congr_uIoo
        rw [uIoo_of_le ha.le]
        intro x hx
        exact congrArg (fun t : ℝ => t ^ 2) (hOn₂ x hx.1)
      _ = _ := by
        have h := intervalIntegral.integral_comp_sub_left (fun x => w x ^ 2)
          (a := 0) (b := a) a
        simpa using h
  have hAI := area_intervalIntegrable hY
  have hVI : IntervalIntegrable (fun x => y x ^ 2) volume (-a) a :=
    (hYc.pow 2).intervalIntegrable
  refine ⟨hY, ?_, ?_⟩
  · have h := intervalIntegral.integral_add_adjacent_intervals
      (hAI.mono hSub₁ le_rfl) (hAI.mono hSub₂ le_rfl)
    rw [hArea₁, hArea₂] at h
    unfold slabArea
    linarith
  · have h := intervalIntegral.integral_add_adjacent_intervals
      (hVI.mono hSub₁ le_rfl) (hVI.mono hSub₂ le_rfl)
    rw [hVolume₁, hVolume₂] at h
    linarith

theorem inverse_coordinate_competitor {a r d : ℝ} {Q : ℝ → ℝ}
    (ha : 0 < a) (hr : 0 < r) (hd : 0 < d) (hQ : Continuous Q)
    (hQpos : ∀ u, d ≤ Q u) (hwidth : (∫ u in (0 : ℝ)..1, Q u) = a) :
    ∃ y : ℝ → ℝ, Admissible a (2 * ∫ u in (0 : ℝ)..1, (r * u) ^ 2 * Q u) y ∧
      slabArea a y = 2 * ∫ u in (0 : ℝ)..1, r * u * Real.sqrt (Q u ^ 2 + r ^ 2) := by
  obtain ⟨e, he⟩ := exists_integral_orderIso hQ hd hQpos
  have h0 : e 0 = 0 := by simp [he]
  have h1 : e 1 = a := (he 1).trans hwidth
  have hder (u : ℝ) : HasDerivAt e (Q u) u := by
    rw [show (e : ℝ → ℝ) = (fun z => ∫ t in (0 : ℝ)..z, Q t) from funext he]
    exact intervalIntegral.integral_hasDerivAt_right (hQ.intervalIntegrable 0 u)
      hQ.stronglyMeasurable.stronglyMeasurableAtFilter hQ.continuousAt
  let w (x : ℝ) := r * e.symm x
  have hR (u : ℝ) : HasDerivAt (fun z => r * z) r u := by
    simpa using (hasDerivAt_id u).const_mul r
  have h := parametric_profile (a := 0) (b := 1) zero_lt_one continuousOn_const hQ.continuousOn
    (fun u _ => hR u) (fun u _ => hder u) (fun u _ => hd.trans_le (hQpos u))
  change ContDiffOn ℝ 1 w (Icc (e 0) (e 1)) ∧ _ at h
  rw [h0, h1] at h
  let y (x : ℝ) := w (a - |x|)
  obtain ⟨hY, hA, hV⟩ := mirrored_profile ha h.1
  have hz : w 0 = 0 := by
    have h := e.symm_apply_apply 0
    rw [h0] at h
    simp [w, h]
  have hy0 : y (-a) = 0 := by simp [y, abs_of_pos ha, hz]
  have hy1 : y a = 0 := by simp [y, abs_of_pos ha, hz]
  have hyn (x : ℝ) (hx : x ∈ Icc (-a) a) : 0 ≤ y x := by
    have heS : e.symm 0 = 0 := by simpa only [h0] using e.symm_apply_apply 0
    have hxa : 0 ≤ a - |x| := sub_nonneg.mpr (abs_le.mpr hx)
    have h := e.symm.monotone hxa
    rw [heS] at h
    exact mul_nonneg hr.le h
  have hWa : (∫ x in (0 : ℝ)..a, normalizedArea w x) =
      ∫ u in (0 : ℝ)..1, r * u * Real.sqrt (Q u ^ 2 + r ^ 2) := h.2.1
  have hWv : (∫ x in (0 : ℝ)..a, w x ^ 2) =
      ∫ u in (0 : ℝ)..1, (r * u) ^ 2 * Q u := h.2.2
  exact ⟨y, ⟨hY, hy0, hy1, hyn, by rw [hV, hWv]⟩, by rw [hA, hWa]⟩

end RevolvedSlab


namespace RevolvedSlab

open Filter Function MeasureTheory Set
open scoped Interval NNReal Topology

noncomputable def heightSpeed (l u : ℝ) : ℝ := horizontal l u / vertical l u

theorem horizontal_le_sq {l u : ℝ} (hl : 1 ≤ l) (hu : u ∈ Icc (0 : ℝ) 1) :
    horizontal l u ≤ u ^ 2 := by
  have hsq : u ^ 2 ≤ 1 := by nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]
  unfold horizontal
  apply max_le _ (sq_nonneg u)
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hsq)]

theorem vertical_pos {l u : ℝ} (hl : 1 ≤ l) (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < vertical l u := by
  have hh : horizontal l u < u :=
    (horizontal_le_sq hl (Ioo_subset_Icc_self hu)).trans_lt (by nlinarith [mul_pos hu.1 (sub_pos.mpr hu.2)])
  have hp0 : 0 ≤ horizontal l u := le_max_right _ _
  apply Real.sqrt_pos.2
  nlinarith [mul_pos (sub_pos.mpr hh) (add_pos_of_pos_of_nonneg hu.1 hp0)]

theorem heightSpeed_nonneg (l u : ℝ) : 0 ≤ heightSpeed l u :=
  div_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)

theorem heightSpeed_le {l u : ℝ} (hl : 1 ≤ l) (hu : u ∈ Ioo (0 : ℝ) 1) :
    heightSpeed l u ≤ 1 / Real.sqrt (1 - u) := by
  have hu0 := hu.1.le
  have hu1 : u ^ 2 ≤ u := by nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu.2.le)]
  have hp0 : 0 ≤ horizontal l u := le_max_right _ _
  have hps := horizontal_le_sq hl (Ioo_subset_Icc_self hu)
  have hpp : (horizontal l u) ^ 2 ≤ (u ^ 2) ^ 2 :=
    pow_le_pow_left₀ hp0 hps _
  have hQ : u * Real.sqrt (1 - u) ≤ vertical l u := by
    have h1 : u * Real.sqrt (1 - u) = Real.sqrt (u ^ 2 * (1 - u)) := by
      rw [Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu0]
    rw [h1]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu1)]
  apply (div_le_div_iff₀ (vertical_pos hl hu) (Real.sqrt_pos.2 (sub_pos.mpr hu.2))).2
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_right (hps.trans hu1) (Real.sqrt_nonneg _)).trans hQ

theorem heightSpeed_integrable {l : ℝ} (hl : 1 ≤ l) :
    IntervalIntegrable (heightSpeed l) volume 0 1 := by
  have hbase : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hcap : IntervalIntegrable (fun u : ℝ => (1 - u) ^ (-(1 / 2) : ℝ)) volume 0 1 := by
    simpa using (hbase.comp_sub_left 1).symm
  have hm : Measurable (heightSpeed l) :=
    (continuous_horizontal l).measurable.div (continuous_vertical l).measurable
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le (μ := volume) zero_le_one).1 hcap
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (μ := volume) zero_le_one).2
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (heightSpeed_nonneg l u)]
  rw [Real.rpow_neg (sub_nonneg.mpr hu.2.le), ← Real.sqrt_eq_rpow, ← one_div]
  exact heightSpeed_le hl hu

theorem heightSpeed_continuousWithin {l : ℝ} (hl : 1 ≤ l) :
    ContinuousOn (heightSpeed l) (Ioo 0 1) :=
  (continuous_horizontal l).continuousOn.div (continuous_vertical l).continuousOn
    (fun _ hz => (vertical_pos hl hz).ne')

theorem heightSpeed_below {l u : ℝ} (hl : 1 < l) (hu : u ∈ Icc 0 (shape l 1)) :
    heightSpeed l u = 0 := by
  have hl' := zero_lt_one.trans hl
  have hs : shape l 1 ^ 2 = 1 - 1 / l := by
    unfold shape
    rw [Real.sq_sqrt (radicands_pos hl (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)).1.le]
    norm_num [shapeSq]
  have hu2 : u ^ 2 ≤ shape l 1 ^ 2 := pow_le_pow_left₀ hu.1 hu.2 _
  have hmul := mul_le_mul_of_nonneg_left (hu2.trans_eq hs) hl'.le
  have he : l * (1 - 1 / l) = l - 1 := by field_simp [hl'.ne']
  rw [he] at hmul
  unfold heightSpeed horizontal
  rw [max_eq_right (by linarith), zero_div]

theorem height_moment_change {l : ℝ} (hl : 1 < l) (n : ℕ) :
    (∫ u in (0 : ℝ)..1, u ^ n * heightSpeed l u) =
      ∫ z in (0 : ℝ)..1, shape l z ^ n * speed l z := by
  let g (u : ℝ) := u ^ n * heightSpeed l u
  let f' (z : ℝ) := -z / (l * shape l z)
  have hbeta : shape l 1 ≤ 1 := by
    unfold shape
    exact (Real.sqrt_le_sqrt (shapeSq_bounds hl.le (show (1 : ℝ) ∈ Icc 0 1 by simp)).2.1).trans_eq
      Real.sqrt_one
  have hbin : 0 ≤ shape l 1 := Real.sqrt_nonneg _
  have hgI : IntervalIntegrable g volume 0 1 :=
    (heightSpeed_integrable hl.le).continuousOn_mul (continuous_id.pow n).continuousOn
  have hshape (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : shape l z ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt (shapeSq_bounds hl.le hz).2.1).trans_eq Real.sqrt_one⟩
  have hshape' (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) : shape l z ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_pos.2 (radicands_pos hl (Ioo_subset_Icc_self hz)).1, ?_⟩
    have h : shapeSq l z < 1 := sub_lt_self _ (div_pos (pow_pos hz.1 2) (zero_lt_one.trans hl))
    exact (Real.sqrt_lt_sqrt (radicands_pos hl (Ioo_subset_Icc_self hz)).1.le h).trans_eq Real.sqrt_one
  have hcomp (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
      (g ∘ shape l) z * f' z = -(shape l z ^ n * speed l z) := by
    have hno := normal_coordinates hl (Ioo_subset_Icc_self hz)
    have hFac : factor l z ≠ 0 := (Real.sqrt_pos.2 (radicands_pos hl (Ioo_subset_Icc_self hz)).2).ne'
    have hS : shape l z ≠ 0 := (hshape' z hz).1.ne'
    simp only [Function.comp_apply, g, f', heightSpeed, speed, hno.1, hno.2]
    field_simp [(zero_lt_one.trans hl).ne', hFac, hS, hz.1.ne']
  have hgoodC : ContinuousOn (fun z => -(shape l z ^ n * speed l z)) (Icc 0 1) :=
    ((((continuous_shape l).pow n).continuousOn.mul (speed_continuousOn hl)).neg)
  have hgood : IntervalIntegrable (fun z => -(shape l z ^ n * speed l z)) volume 0 1 :=
    hgoodC.intervalIntegrable_of_Icc zero_le_one
  have hcompI : IntervalIntegrable (fun z => (g ∘ shape l) z * f' z) volume 0 1 :=
    hgood.congr_uIoo (by rw [uIoo_of_le zero_le_one]; exact fun z hz => (hcomp z hz).symm)
  have hgC : ContinuousOn g (shape l '' Ioo (0 : ℝ) 1) :=
    ((continuous_id.pow n).continuousOn.mul (heightSpeed_continuousWithin hl.le)).mono
      (image_subset_iff.mpr hshape')
  have hgImgI : IntegrableOn g (shape l '' uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) zero_le_one).1 hgI).mono_set
      (image_subset_iff.mpr hshape)
  have hinteg := intervalIntegral.integral_comp_mul_deriv''' (a := 0) (b := 1)
    (f := shape l) (f' := f') (g := g)
    (continuous_shape l).continuousOn
    (by simpa using fun z hz => (shape_derivative hl (Ioo_subset_Icc_self hz)).hasDerivWithinAt)
    (by simpa using hgC) hgImgI ((intervalIntegrable_iff').1 hcompI)
  have hcompEq : (∫ z in (0 : ℝ)..1, (g ∘ shape l) z * f' z) =
      -(∫ z in (0 : ℝ)..1, shape l z ^ n * speed l z) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le zero_le_one]
    exact hcomp
  have hx0 : shape l 0 = 1 := by simp [shape, shapeSq]
  rw [hcompEq, hx0, intervalIntegral.integral_symm (shape l 1) 1] at hinteg
  have hlow : (∫ u in (0 : ℝ)..shape l 1, g u) = 0 := by
    calc
      _ = ∫ _ in (0 : ℝ)..shape l 1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hbin]
        intro u hu
        simp [g, heightSpeed_below hl hu]
      _ = _ := intervalIntegral.integral_zero
  have hm₁ : uIcc (0 : ℝ) (shape l 1) ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hbin, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hbeta
  have hm₂ : uIcc (shape l 1) 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hbeta, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hbin le_rfl
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (hgI.mono hm₁ le_rfl) (hgI.mono hm₂ le_rfl)
  rw [hlow, zero_add] at hsum
  change (∫ u in (0 : ℝ)..1, g u) = _
  linarith

end RevolvedSlab


namespace RevolvedSlab

open Filter Function MeasureTheory Set
open scoped Interval NNReal Topology

noncomputable def regularized (l e u : ℝ) : ℝ :=
  horizontal l u / max e (vertical l u) + e

noncomputable def regularizedMoment (l e : ℝ) (n : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1, u ^ n * regularized l e u

theorem regularized_zero (l u : ℝ) : regularized l 0 u = heightSpeed l u := by
  have h : 0 ≤ vertical l u := Real.sqrt_nonneg _
  simp [regularized, heightSpeed, max_eq_right h]

theorem regularized_lower {l e : ℝ} (he : 0 ≤ e) (u : ℝ) : e ≤ regularized l e u := by
  unfold regularized
  exact le_add_of_nonneg_left (div_nonneg (le_max_right _ _) (he.trans (le_max_left _ _)))

theorem regularized_continuous {l e : ℝ} (he : 0 < e) : Continuous (regularized l e) :=
  ((continuous_horizontal l).div (continuous_const.max (continuous_vertical l))
    (fun u => (he.trans_le (le_max_left e (vertical l u))).ne')).add continuous_const

theorem regularized_measurable (l e : ℝ) : Measurable (regularized l e) :=
  ((continuous_horizontal l).measurable.div
    (continuous_const.max (continuous_vertical l)).measurable).add measurable_const

theorem regularized_bound {l e u : ℝ} (hl : 1 ≤ l) (he : e ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 ≤ regularized l e u ∧ regularized l e u ≤ heightSpeed l u + 1 := by
  refine ⟨he.1.trans (regularized_lower he.1 u), ?_⟩
  unfold regularized heightSpeed
  exact add_le_add (div_le_div_of_nonneg_left (le_max_right _ _)
    (vertical_pos hl hu) (le_max_right _ _)) he.2

theorem regularized_parameter_continuous {l u : ℝ} (hl : 1 ≤ l) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun e => regularized l e u) 0 :=
  ((continuousAt_const.div (continuousAt_id.max continuousAt_const)
    ((vertical_pos hl hu).trans_le (le_max_right (0 : ℝ) _)).ne')).add continuousAt_id

theorem moment_continuous_at_zero {l : ℝ} (hl : 1 ≤ l) (n : ℕ) :
    ContinuousWithinAt (fun e => regularizedMoment l e n) (Icc 0 1) 0 := by
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by rw [ae_iff]; simp
  have hdom : IntervalIntegrable (fun u => heightSpeed l u + 1) volume 0 1 :=
    (heightSpeed_integrable hl).add intervalIntegrable_const
  apply intervalIntegral.continuousWithinAt_of_dominated_interval (μ := volume)
    (bound := fun u => heightSpeed l u + 1)
  · exact Eventually.of_forall fun e => ((continuous_id.pow n).measurable.mul
      (regularized_measurable l e)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with e he
    filter_upwards [hne] with u hu1 hu
    rw [uIoc_of_le zero_le_one] at hu
    have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩
    have hh := regularized_bound hl he hu'
    have hn := pow_nonneg hu.1.le n
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn hh.1)]
    exact (mul_le_of_le_one_left hh.1 (pow_le_one₀ hu.1.le hu.2)).trans hh.2
  · exact hdom
  · filter_upwards [hne] with u hu1 hu
    rw [uIoc_of_le zero_le_one] at hu
    have h := regularized_parameter_continuous hl ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩
    exact (continuousAt_const.mul h).continuousWithinAt

theorem recovery_near_limit {a l r v : ℝ} (ha : 0 < a) (hl : 1 ≤ l) (hr : 0 < r)
    (hW : 0 < regularizedMoment l 0 0) (hV : 0 < regularizedMoment l 0 2)
    (hw : a = r * regularizedMoment l 0 0) (hv : v = 2 * r ^ 3 * regularizedMoment l 0 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ y, Admissible a v y ∧
      slabArea a y < (2 * r ^ 2) * (∫ u in (0 : ℝ)..1,
        u * Real.sqrt (1 + heightSpeed l u ^ 2)) + η := by
  let c (e : ℝ) := a / regularizedMoment l e 0
  let R (e : ℝ) := Real.sqrt (v / (2 * c e * regularizedMoment l e 2))
  let Q (e u : ℝ) := c e * regularized l e u
  let area (e : ℝ) := 2 * ∫ u in (0 : ℝ)..1,
    R e * u * Real.sqrt (Q e u ^ 2 + R e ^ 2)
  let I := Icc (0 : ℝ) 1
  have hc0 : c 0 = r := by
    change a / regularizedMoment l 0 0 = r
    exact (div_eq_iff hW.ne').2 hw
  have hR0 : R 0 = r := by
    have hq : (2 * r ^ 3 * regularizedMoment l 0 2) / (2 * r * regularizedMoment l 0 2) =
        r ^ 2 := by field_simp [hr.ne', hV.ne']
    unfold R
    rw [hc0, hv, hq, Real.sqrt_sq hr.le]
  have hvc : ContinuousWithinAt (fun e => regularizedMoment l e 2) I 0 :=
    moment_continuous_at_zero hl 2
  have hwc : ContinuousWithinAt (fun e => regularizedMoment l e 0) I 0 :=
    moment_continuous_at_zero hl 0
  have hc : ContinuousWithinAt c I 0 := continuousWithinAt_const.div hwc hW.ne'
  have hR : ContinuousWithinAt R I 0 :=
    (continuousWithinAt_const.div ((continuousWithinAt_const.mul hc).mul hvc)
      (by change 2 * c 0 * regularizedMoment l 0 2 ≠ 0; rw [hc0]; positivity)).sqrt
  have hcloseC : ∀ᶠ e in 𝓝[I] 0, c e ∈ Ioo (0 : ℝ) (r + 1) := by
    apply hc.eventually
    rw [hc0]
    exact Ioo_mem_nhds hr (lt_add_one _)
  have hcloseR : ∀ᶠ e in 𝓝[I] 0, R e ∈ Ioo (0 : ℝ) (r + 1) := by
    apply hR.eventually
    rw [hR0]
    exact Ioo_mem_nhds hr (lt_add_one _)
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by rw [ae_iff]; simp
  have hA : ContinuousWithinAt area I 0 := by
    apply ContinuousWithinAt.const_mul
    apply intervalIntegral.continuousWithinAt_of_dominated_interval (μ := volume)
      (bound := fun u => (r + 1) ^ 2 * (2 * (heightSpeed l u + 1)))
    · refine Eventually.of_forall fun e => ?_
      have hQm : Measurable (Q e) := measurable_const.mul (regularized_measurable l e)
      exact ((measurable_const.mul measurable_id).mul
        (((hQm.pow_const 2).add measurable_const).sqrt)).aestronglyMeasurable
    · filter_upwards [hcloseC, hcloseR, self_mem_nhdsWithin] with e hec her he
      filter_upwards [hne] with u hu1 hu
      rw [uIoc_of_le zero_le_one] at hu
      have hh := regularized_bound hl he ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩
      have hqn : 0 ≤ Q e u := mul_nonneg hec.1.le hh.1
      have hs : Real.sqrt (Q e u ^ 2 + R e ^ 2) ≤ Q e u + R e := by
        apply Real.sqrt_le_iff.2
        refine ⟨add_nonneg hqn her.1.le, ?_⟩
        nlinarith [mul_nonneg hqn her.1.le]
      have hb : Q e u ≤ (r + 1) * (heightSpeed l u + 1) :=
        mul_le_mul hec.2.le hh.2 hh.1 (by positivity)
      have hru : R e * u ≤ r + 1 :=
        (mul_le_of_le_one_right her.1.le hu.2).trans her.2.le
      have hsum : Q e u + R e ≤ (r + 1) * (2 * (heightSpeed l u + 1)) := by
        have hRL : R e ≤ r + 1 := her.2.le
        nlinarith only [hb, hRL, heightSpeed_nonneg l u,
          mul_nonneg hr.le (heightSpeed_nonneg l u)]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg her.1.le hu.1.le)
        (Real.sqrt_nonneg _))]
      calc
        _ ≤ (r + 1) * ((r + 1) * (2 * (heightSpeed l u + 1))) :=
          mul_le_mul hru (hs.trans hsum) (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by ring
    · exact (((heightSpeed_integrable hl).add intervalIntegrable_const).const_mul 2).const_mul _
    · filter_upwards [hne] with u hu1 hu
      rw [uIoc_of_le zero_le_one] at hu
      have hreg := (regularized_parameter_continuous hl ⟨hu.1,
        lt_of_le_of_ne hu.2 hu1⟩).continuousWithinAt (s := I)
      exact (hR.mul continuousWithinAt_const).mul
        ((((hc.mul hreg).pow 2).add (hR.pow 2)).sqrt)
  have hArea0 : area 0 = (2 * r ^ 2) *
      (∫ u in (0 : ℝ)..1, u * Real.sqrt (1 + heightSpeed l u ^ 2)) := by
    unfold area
    rw [hR0, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    have hq : Q 0 u = r * heightSpeed l u := by unfold Q; rw [hc0, regularized_zero]
    have he : (r * heightSpeed l u) ^ 2 + r ^ 2 =
        r ^ 2 * (1 + heightSpeed l u ^ 2) := by ring
    simp only [hq, he, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    ring
  have hf : 𝓝[Ioc (0 : ℝ) 1] 0 ≤ 𝓝[I] 0 :=
    nhdsWithin_mono _ Ioc_subset_Icc_self
  have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
    infer_instance
  have hlt : ∀ᶠ e in 𝓝[Ioc (0 : ℝ) 1] 0, area e < area 0 + η :=
    (hA.mono_left hf).eventually (Iio_mem_nhds (lt_add_of_pos_right _ hη))
  have hpv : ∀ᶠ e in 𝓝[Ioc (0 : ℝ) 1] 0, 0 < regularizedMoment l e 2 :=
    (hvc.mono_left hf).eventually (lt_mem_nhds hV)
  obtain ⟨e, he, hec, her, hve, hle⟩ :
      ∃ e, e ∈ Ioc (0 : ℝ) 1 ∧ c e ∈ Ioo 0 (r + 1) ∧ R e ∈ Ioo 0 (r + 1) ∧
        0 < regularizedMoment l e 2 ∧ area e < area 0 + η :=
    (show ∀ᶠ e in 𝓝[Ioc (0 : ℝ) 1] 0, _ from by
      filter_upwards [self_mem_nhdsWithin, hcloseC.filter_mono hf, hcloseR.filter_mono hf, hpv, hlt]
        with e he hc hr hv hl using ⟨he, hc, hr, hv, hl⟩).exists
  have hwQ : (∫ u in (0 : ℝ)..1, Q e u) = a := by
    have hp : regularizedMoment l e 0 ≠ 0 := by
      intro hz
      dsimp [c] at hec
      simp [hz] at hec
    unfold Q
    rw [intervalIntegral.integral_const_mul]
    have h0 : (∫ u in (0 : ℝ)..1, regularized l e u) = regularizedMoment l e 0 := by
      simp [regularizedMoment]
    rw [h0]
    dsimp [c]
    field_simp [hp]
  obtain ⟨y, had, hay⟩ := inverse_coordinate_competitor (Q := Q e) (r := R e) ha her.1
    (mul_pos hec.1 he.1) (continuous_const.mul (regularized_continuous he.1))
    (fun u => mul_le_mul_of_nonneg_left (regularized_lower he.1.le u) hec.1.le) hwQ
  have hvQ : 2 * (∫ u in (0 : ℝ)..1, (R e * u) ^ 2 * Q e u) = v := by
    have heq : (fun u => (R e * u) ^ 2 * Q e u) =
        fun u => (R e ^ 2 * c e) * (u ^ 2 * regularized l e u) := by funext u; unfold Q; ring
    rw [heq, intervalIntegral.integral_const_mul]
    change 2 * ((R e ^ 2 * c e) * regularizedMoment l e 2) = v
    unfold R
    have hvn : 0 ≤ v := by rw [hv]; positivity
    have hpos : 0 ≤ 2 * c e * regularizedMoment l e 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hec.1.le) hve.le
    rw [Real.sq_sqrt (div_nonneg hvn hpos)]
    field_simp [hec.1.ne', hve.ne']
  rw [hvQ] at had
  change slabArea a y = area e at hay
  rw [hArea0] at hle
  exact ⟨y, had, hay.trans_lt hle⟩

end RevolvedSlab


namespace RevolvedSlab

open Filter Function MeasureTheory Set
open scoped Interval NNReal Topology

/-- Characterization of the infimum without committing to a particular encoding of (sInf). -/
def IsAreaInfimum (a v B : ℝ) : Prop :=
  (∀ y, Admissible a v y → B ≤ slabArea a y) ∧
  ∀ ε > 0, ∃ y, Admissible a v y ∧ slabArea a y < B + ε

theorem height_area_moments {l : ℝ} (hl : 1 ≤ l) :
    (∫ u in (0 : ℝ)..1, u * Real.sqrt (1 + heightSpeed l u ^ 2)) =
      calibrationMoment l + l * regularizedMoment l 0 2 + (1 - l) * regularizedMoment l 0 0 := by
  let k := heightSpeed l
  have hV : IntervalIntegrable (vertical l) volume 0 1 :=
    (continuous_vertical l).intervalIntegrable _ _
  have hK : IntervalIntegrable k volume 0 1 := heightSpeed_integrable hl
  have hK2 : IntervalIntegrable (fun u => u ^ 2 * k u) volume 0 1 :=
    hK.continuousOn_mul (continuous_id.pow 2).continuousOn
  have hpoint (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      u * Real.sqrt (1 + k u ^ 2) =
        vertical l u + l * (u ^ 2 * k u) + (1 - l) * k u := by
    let p := horizontal l u
    let q := vertical l u
    have hp : 0 ≤ p := le_max_right _ _
    have hq : 0 < q := vertical_pos hl hu
    have hU : p ≤ u := horizontal_le hl hu.1.le hu.2.le
    have hQsq : q ^ 2 = u ^ 2 - p ^ 2 := by
      apply Real.sq_sqrt
      nlinarith [mul_nonneg (sub_nonneg.mpr hU) (add_nonneg hu.1.le hp)]
    have hrad : Real.sqrt (1 + (p / q) ^ 2) = u / q := by
      calc
        _ = Real.sqrt ((u / q) ^ 2) := by
          congr 1
          field_simp [hq.ne']
          linarith
        _ = _ := Real.sqrt_sq (div_nonneg hu.1.le hq.le)
    have hnorm : u * (u / q) = q + p * (p / q) := by
      field_simp [hq.ne']
      linarith
    have hpK : p * (p / q) = (1 - l + l * u ^ 2) * (p / q) := by
      rcases le_total (1 - l + l * u ^ 2) 0 with h | h
      · simp [p, horizontal, max_eq_right h]
      · simp [p, horizontal, max_eq_left h]
    change u * Real.sqrt (1 + (p / q) ^ 2) =
      q + l * (u ^ 2 * (p / q)) + (1 - l) * (p / q)
    rw [hrad, hnorm, hpK]
    ring
  have h1 : regularizedMoment l 0 2 = ∫ u in (0 : ℝ)..1, u ^ 2 * k u := by
    simp [regularizedMoment, regularized_zero, k]
  have h0 : regularizedMoment l 0 0 = ∫ u in (0 : ℝ)..1, k u := by
    simp [regularizedMoment, regularized_zero, k]
  calc
    _ = ∫ u in (0 : ℝ)..1, vertical l u + l * (u ^ 2 * k u) + (1 - l) * k u := by
      apply intervalIntegral.integral_congr_uIoo
      rw [uIoo_of_le zero_le_one]
      exact hpoint
    _ = _ := by
      rw [intervalIntegral.integral_add (hV.add (hK2.const_mul l)) (hK.const_mul (1 - l)),
        intervalIntegral.integral_add hV (hK2.const_mul l), h1, h0]
      simp [calibrationMoment, intervalIntegral.integral_const_mul]

theorem regularized_moments_high {l : ℝ} (hl : 1 < l) :
    regularizedMoment l 0 0 = widthMoment l ∧
      regularizedMoment l 0 2 = volumeMoment l := by
  constructor
  · simpa [regularizedMoment, regularized_zero, widthMoment] using height_moment_change hl 0
  · unfold regularizedMoment volumeMoment
    simp only [regularized_zero]
    rw [height_moment_change hl 2]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro z hz
    have h : shape l z ^ 2 = shapeSq l z := Real.sq_sqrt (radicands_pos hl hz).1.le
    exact congrArg (fun x => x * speed l z) h

theorem high_volume_infimum {a v : ℝ} (ha : 0 < a) (hv : 4 * a ^ 3 / 3 < v) :
    ∃ l r, 1 < l ∧ 0 < r ∧ a = r * widthMoment l ∧ v = 2 * r ^ 3 * volumeMoment l ∧
      let B := areaBound l v (2 * a) (calibrationMoment l) r
      IsAreaInfimum a v B ∧ ∀ y, Admissible a v y → B < slabArea a y := by
  obtain ⟨l, r, hl, hr, hw, hV, hge⟩ := exists_high_volume_certificate ha hv
  refine ⟨l, r, hl, hr, hw, hV, ⟨fun y hy => (hge y hy).le, ?_⟩, hge⟩
  intro ε hε
  have hW0 := widthMoment_pos hl.le
  have hM0 : 0 < volumeMoment l := by
    have h : 0 < 1 - 1 / l := sub_pos.mpr
      ((div_lt_iff₀ (zero_lt_one.trans hl)).2 (by simpa using hl))
    exact (mul_pos h hW0).trans_le (volumeMoment_ge hl.le)
  have he := regularized_moments_high hl
  obtain ⟨y, hy, hclose⟩ := recovery_near_limit ha hl.le hr
    (he.1 ▸ hW0) (he.2 ▸ hM0) (he.1 ▸ hw) (he.2 ▸ hV) hε
  have heq : areaBound l v (2 * a) (calibrationMoment l) r =
      2 * r ^ 2 * (calibrationMoment l + l * volumeMoment l + (1 - l) * widthMoment l) := by
    unfold areaBound
    rw [hV, hw]
    field_simp [hr.ne']
    ring
  rw [height_area_moments hl.le, he.1, he.2, ← heq] at hclose
  exact ⟨y, hy, hclose⟩

end RevolvedSlab


namespace RevolvedSlab

open Filter Function MeasureTheory Set
open scoped Interval NNReal Topology

noncomputable def sqrtDensity (t : ℝ) : ℝ :=
  (Ioi (0 : ℝ)).indicator (fun z => (1 / 2) * z ^ (-(1 / 2) : ℝ)) t

theorem sqrtDensity_integrable (a b : ℝ) : IntervalIntegrable sqrtDensity volume a b := by
  have hi : IntervalIntegrable (fun z : ℝ => z ^ (-(1 / 2) : ℝ)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  exact intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp
    (hi.const_mul (1 / 2))).indicator measurableSet_Ioi)

theorem sqrt_primitive (x : ℝ) : (∫ t in (0 : ℝ)..x, sqrtDensity t) = Real.sqrt x := by
  by_cases hx : 0 ≤ x
  · calc
      _ = ∫ t in (0 : ℝ)..x, (1 / 2 : ℝ) * t ^ (-(1 / 2) : ℝ) := by
        apply intervalIntegral.integral_congr_uIoo
        rw [uIoo_of_le hx]
        intro t ht
        exact indicator_of_mem ht.1 _
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by norm_num)), Real.sqrt_eq_rpow]
        norm_num <;> ring
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx)]
    calc
      _ = ∫ _ in (0 : ℝ)..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_uIoo
        rw [uIoo_of_ge (le_of_not_ge hx)]
        intro t ht
        exact indicator_of_notMem (not_lt_of_ge ht.2.le) _
      _ = _ := intervalIntegral.integral_zero

theorem sqrt_difference (a b : ℝ) :
    (∫ t in a..b, sqrtDensity t) = Real.sqrt b - Real.sqrt a := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (sqrtDensity_integrable 0 a) (sqrtDensity_integrable a b)
  rw [sqrt_primitive, sqrt_primitive] at h
  linarith

theorem sqrt_affine_ac (r a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => Real.sqrt (r + x)) a b ∧
      AbsolutelyContinuousOnInterval (fun x => Real.sqrt (r - x)) a b := by
  have h₁ : IntervalIntegrable (fun x => sqrtDensity (r + x)) volume a b := by
    convert (sqrtDensity_integrable (r + a) (r + b)).comp_add_left r using 1 <;> ring
  have h₂ : IntervalIntegrable (fun x => sqrtDensity (r - x)) volume a b := by
    convert (sqrtDensity_integrable (r - a) (r - b)).comp_sub_left r using 1 <;> ring
  have ha₁ (x : ℝ) : Real.sqrt (r + x) = Real.sqrt (r + a) +
      ∫ t in a..x, sqrtDensity (r + t) := by
    rw [intervalIntegral.integral_comp_add_left, sqrt_difference]
    ring
  have ha₂ (x : ℝ) : Real.sqrt (r - x) = Real.sqrt (r - a) -
      ∫ t in a..x, sqrtDensity (r - t) := by
    rw [intervalIntegral.integral_comp_sub_left, sqrt_difference]
    ring
  constructor
  · rw [funext ha₁]
    exact contDiff_const.contDiffOn.absolutelyContinuousOnInterval.add
      (h₁.absolutelyContinuousOnInterval_intervalIntegral (by simp))
  · rw [funext ha₂]
    exact contDiff_const.contDiffOn.absolutelyContinuousOnInterval.sub
      (h₂.absolutelyContinuousOnInterval_intervalIntegral (by simp))

noncomputable def sphereProfile (r x : ℝ) : ℝ :=
  Real.sqrt (r + x) * Real.sqrt (r - x)

theorem sphereProfile_nonneg (r x : ℝ) : 0 ≤ sphereProfile r x := by
  unfold sphereProfile
  positivity

theorem sphereProfile_inside {r x : ℝ} (hx : x ∈ Icc (-r) r) :
    sphereProfile r x = Real.sqrt (r ^ 2 - x ^ 2) := by
  have hp : 0 ≤ r + x := by linarith [hx.1]
  rw [sphereProfile, ← Real.sqrt_mul hp]
  congr 1
  ring

theorem sphere_area_inside {r x : ℝ} (hr : 0 < r) (hx : x ∈ Ioo (-r) r) :
    normalizedArea (sphereProfile r) x = r := by
  have ha : 0 < r ^ 2 - x ^ 2 := by
    have h₁ : 0 < r + x := by linarith [hx.1]
    have h₂ : 0 < r - x := by linarith [hx.2]
    nlinarith [mul_pos h₁ h₂]
  let s := Real.sqrt (r ^ 2 - x ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 ha
  have hDer : HasDerivAt (sphereProfile r) (-x / s) x := by
    have hd := (((hasDerivAt_id x).pow 2).const_sub (r ^ 2)).sqrt ha.ne'
    have hd' : HasDerivAt (fun t => Real.sqrt (r ^ 2 - t ^ 2)) (-x / s) x := by
      apply hd.congr_deriv
      simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      change -(2 * x * 1) / (2 * s) = -x / s
      field_simp [hs.ne']
    apply hd'.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact sphereProfile_inside (Ioo_subset_Icc_self ht)
  have hS : sphereProfile r x = s := sphereProfile_inside (Ioo_subset_Icc_self hx)
  have hs2 : s ^ 2 = r ^ 2 - x ^ 2 := Real.sq_sqrt ha.le
  unfold normalizedArea
  rw [hDer.deriv, hS]
  calc
    _ = Real.sqrt (s ^ 2) * Real.sqrt (1 + (-x / s) ^ 2) := by
      rw [Real.sqrt_sq hs.le]
    _ = _ := by
      rw [← Real.sqrt_mul (sq_nonneg s), ← Real.sqrt_sq hr.le]
      congr 1
      field_simp [hs.ne']
      nlinarith

theorem symmetric_integrals_with_zero {f : ℝ → ℝ} {a r : ℝ} (hr : 0 < r) (hra : r ≤ a)
    (hf : IntervalIntegrable f volume (-a) a)
    (hout : ∀ x, x < -r ∨ r < x → f x = 0) :
    (∫ x in -a..a, f x) = ∫ x in -r..r, f x := by
  have ha : a > 0 := hr.trans_le hra
  have hsub {u v : ℝ} (hu : -a ≤ u) (hv : v ≤ a) (huv : u ≤ v) :
      uIcc u v ⊆ uIcc (-a) a := by
    rw [uIcc_of_le huv, uIcc_of_le (by linarith : -a ≤ a)]
    exact Icc_subset_Icc hu hv
  have hna : -a ≤ -r := by linarith
  have hL : (∫ x in -a.. -r, f x) = 0 := by
    calc
      _ = ∫ _ in -a.. -r, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_uIoo
        rw [uIoo_of_le hna]
        exact fun x hx => hout x (Or.inl hx.2)
      _ = _ := intervalIntegral.integral_zero
  have hR : (∫ x in r..a, f x) = 0 := by
    calc
      _ = ∫ _ in r..a, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_uIoo
        rw [uIoo_of_le hra]
        exact fun x hx => hout x (Or.inr hx.1)
      _ = _ := intervalIntegral.integral_zero
  have hmid : -r ≤ r := by linarith
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.mono (hsub le_rfl (by linarith) hna) le_rfl)
    (hf.mono (hsub hna hra hmid) le_rfl)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.mono (hsub le_rfl hra (by linarith)) le_rfl)
    (hf.mono (hsub (by linarith) le_rfl hra) le_rfl)
  linarith

theorem sphere_attains {r a : ℝ} (hr : 0 < r) (hra : r ≤ a) :
    Admissible a (4 * r ^ 3 / 3) (sphereProfile r) ∧ slabArea a (sphereProfile r) = 2 * r ^ 2 := by
  have ha := hr.trans_le hra
  have hpair := sqrt_affine_ac r (-a) a
  have hAC : AbsolutelyContinuousOnInterval (sphereProfile r) (-a) a := hpair.1.mul hpair.2
  have hz (x : ℝ) (hx : x ≤ -r ∨ r ≤ x) : sphereProfile r x = 0 := by
    unfold sphereProfile
    rcases hx with hx | hx
    · rw [Real.sqrt_eq_zero_of_nonpos (show r + x ≤ 0 by linarith), zero_mul]
    · rw [Real.sqrt_eq_zero_of_nonpos (show r - x ≤ 0 by linarith), mul_zero]
  have hz' (x : ℝ) (hx : x < -r ∨ r < x) : sphereProfile r x = 0 :=
    hz x (hx.imp LT.lt.le LT.lt.le)
  have hAI := area_intervalIntegrable hAC
  have hVI : IntervalIntegrable (fun x => sphereProfile r x ^ 2) volume (-a) a :=
    (hAC.continuousOn.pow 2).intervalIntegrable
  have hsub : -r ≤ r := by linarith
  refine ⟨⟨hAC, hz _ (Or.inl (by linarith)), hz _ (Or.inr hra),
    (fun x _ => sphereProfile_nonneg r x), ?_⟩, ?_⟩
  · rw [symmetric_integrals_with_zero hr hra hVI (fun x hx => by simp [hz' x hx])]
    calc
      _ = ∫ x in -r..r, r ^ 2 - x ^ 2 := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hsub]
        intro x hx
        have h₀ : 0 ≤ r + x := by linarith [hx.1]
        have h₁ : 0 ≤ r - x := by linarith [hx.2]
        have h : 0 ≤ r ^ 2 - x ^ 2 := by nlinarith [mul_nonneg h₀ h₁]
        exact (congrArg (fun z : ℝ => z ^ 2) (sphereProfile_inside hx)).trans (Real.sq_sqrt h)
      _ = _ := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          (intervalIntegral.intervalIntegrable_pow 2), intervalIntegral.integral_const, integral_pow]
        simp only [smul_eq_mul]
        ring
  · unfold slabArea
    rw [symmetric_integrals_with_zero hr hra hAI (fun x hx => by simp [normalizedArea, hz' x hx])]
    calc
      _ = ∫ _ in -r..r, r := by
        apply intervalIntegral.integral_congr_uIoo
        rw [uIoo_of_le hsub]
        exact fun _ hx => sphere_area_inside hr hx
      _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring

theorem small_volume_infimum {r a : ℝ} (hr : 0 < r) (hra : r ≤ a) :
    IsAreaInfimum a (4 * r ^ 3 / 3) (2 * r ^ 2) := by
  have ha := hr.trans_le hra
  obtain ⟨had, hA⟩ := sphere_attains hr hra
  exact ⟨fun _ hy => area_ge_spherical ha hr hy, fun e he =>
    ⟨sphereProfile r, had, hA.trans_lt (lt_add_of_pos_right _ he)⟩⟩

end RevolvedSlab


open Set
open scoped Interval

theorem OMA.solution : type_of% @OMA.S_mo_326846.main := by
  intro a v ha
  refine ⟨?_, ?_, ?_⟩
  · intro hv
    subst v
    let y (_ : ℝ) : ℝ := 0
    have hyC : ContDiffOn ℝ 1 y (uIcc (-a) a) := contDiff_const.contDiffOn
    have had : RevolvedSlab.Admissible a 0 y :=
      ⟨hyC.absolutelyContinuousOnInterval, rfl, rfl, fun _ _ => le_rfl, by simp [y]⟩
    have harea : RevolvedSlab.slabArea a y = 0 := by
      simp [RevolvedSlab.slabArea, RevolvedSlab.normalizedArea, y]
    refine ⟨⟨?_, ?_⟩, ⟨y, had, harea⟩⟩
    · intro z hz
      have hz' : RevolvedSlab.Admissible a 0 z := hz
      change 0 ≤ ∫ x in -a..a, RevolvedSlab.normalizedArea z x
      exact intervalIntegral.integral_nonneg (by linarith) fun x hx =>
        mul_nonneg (hz'.2.2.2.1 x hx) (Real.sqrt_nonneg _)
    · intro ε hε
      exact ⟨y, had, harea.trans_lt (lt_add_of_pos_right _ hε)⟩
  · intro hv hs
    have hC : ContinuousOn (fun r : ℝ => 4 * r ^ 3 / 3) (Icc 0 a) := by fun_prop
    have hi : v ∈ Icc ((fun r : ℝ => 4 * r ^ 3 / 3) 0) ((fun r : ℝ => 4 * r ^ 3 / 3) a) :=
      ⟨by simpa using hv.le, hs⟩
    obtain ⟨r, hrange, hrvol⟩ := intermediate_value_Icc ha.le hC hi
    have hrp : 0 < r := by
      refine lt_of_le_of_ne hrange.1 ?_
      intro he
      rw [← he] at hrvol
      norm_num at hrvol
      linarith
    refine ⟨r, hrp, hrange.2, hrvol.symm, ?_⟩
    rw [← hrvol]
    refine ⟨RevolvedSlab.small_volume_infimum hrp hrange.2, RevolvedSlab.sphereProfile r, ?_⟩
    exact RevolvedSlab.sphere_attains hrp hrange.2
  · exact RevolvedSlab.high_volume_infimum ha
