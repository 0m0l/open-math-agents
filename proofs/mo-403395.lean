import OMAStatements.S_mo_403395

open Real Set MeasureTheory intervalIntegral

namespace OMA.S_mo_403395

noncomputable section

private def g (x : ℝ) : ℝ := -log (1 - sin x) / sin x

private lemma half_pi_pos : 0 < (π / 2) := by positivity

private lemma sin_lt_one_on_half {x : ℝ} (hx₀ : 0 ≤ x) (hx : x < (π / 2)) : sin x < 1 := by
  simpa only [sin_pi_div_two] using
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos] : -(π / 2) ≤ x) le_rfl hx

private lemma two_sin_half_sq (x : ℝ) : 2 * sin (x / 2) ^ 2 = 1 - cos x := by
  have h := cos_two_mul_eq_one_sub (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  linarith

private lemma half_pi_kernel_log (x : ℝ) :
    2 * sin ((π / 2 - x) / 2) ^ 2 = 1 - sin x := by
  rw [two_sin_half_sq, cos_pi_div_two_sub]

private lemma g_integrable : IntervalIntegrable g volume 0 (π / 2) := by
  have hp := half_pi_pos
  have hmid : π / 4 < (π / 2) := by linarith
  have hbound : 0 < 1 - sin (π / 4) :=
    sub_pos.mpr (sin_lt_one_on_half (by positivity) hmid)
  have hlo : IntervalIntegrable g volume 0 (π / 4) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity : 0 ≤ π / 4)]
    have hc : IntegrableOn (fun _ : ℝ => (1 - sin (π / 4))⁻¹) (Ioo 0 (π / 4)) :=
      integrableOn_const (by simp)
    have hm : Measurable g := by unfold g; fun_prop
    refine hc.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])
    have hs' : sin x ≤ sin (π / 4) :=
      (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hx.1]) hmid.le hx.2).le
    have ht : 0 < 1 - sin x := by linarith
    have hlog := one_sub_inv_le_log_of_pos ht
    have hg : 0 ≤ g x :=
      div_nonneg (neg_nonneg.mpr (log_nonpos ht.le (by linarith))) hs.le
    rw [Real.norm_of_nonneg hg]
    calc
      g x ≤ (1 - sin x)⁻¹ := by
        unfold g
        apply (div_le_iff₀ hs).mpr
        have hmul : (1 - sin x)⁻¹ * (1 - sin x) = 1 :=
          inv_mul_cancel₀ ht.ne'
        linarith
      _ ≤ (1 - sin (π / 4))⁻¹ := inv_anti₀ hbound (by linarith)
  have hhi : IntervalIntegrable g volume (π / 4) (π / 2) := by
    have han : AnalyticOnNhd ℝ (fun x : ℝ => 1 - sin x) (uIcc (π / 4) (π / 2)) :=
      analyticOnNhd_const.sub analyticOnNhd_sin
    have hlog : IntervalIntegrable (fun x : ℝ => log (1 - sin x)) volume (π / 4) (π / 2) :=
      han.meromorphicOn.intervalIntegrable_log
    have hden : ContinuousOn (fun x : ℝ => (sin x)⁻¹) (uIcc (π / 4) (π / 2)) := by
      rw [uIcc_of_le hmid.le]
      exact continuous_sin.continuousOn.inv₀ fun x hx =>
        (sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, pi_pos])).ne'
    change IntervalIntegrable (fun x => -log (1 - sin x) / sin x) volume (π / 4) (π / 2)
    simpa only [div_eq_mul_inv, Pi.neg_apply] using hlog.neg.mul_continuousOn hden
  exact hlo.trans hhi

/- The logarithmic quotient is the marginal of a permutation-invariant kernel
on the triangle of triples with sum π and all three coordinates in (0, π/2). -/
private def triangle : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo 0 (π / 2) ∧ p.2 ∈ Ioo 0 (π / 2) ∧ (π / 2) < p.1 + p.2}

private def rawKernel (x y : ℝ) : ℝ :=
  (4 * sin (x / 2) * sin (y / 2) * sin ((π - x - y) / 2))⁻¹

private def kernel : ℝ × ℝ → ℝ :=
  triangle.indicator fun p => rawKernel p.1 p.2

private lemma triangle_measurable : MeasurableSet triangle := by
  exact (measurableSet_Ioo.preimage measurable_fst).inter
    ((measurableSet_Ioo.preimage measurable_snd).inter
      (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)))

private lemma kernel_measurable : Measurable kernel := by
  refine Measurable.indicator ?_ triangle_measurable
  unfold rawKernel
  fun_prop

private lemma kernel_swap (x y : ℝ) : kernel (x, y) = kernel (y, x) := by
  have h : (x, y) ∈ triangle ↔ (y, x) ∈ triangle := by
    simp only [triangle, mem_ofPred_eq, add_comm y x]
    tauto
  by_cases hx : (x, y) ∈ triangle
  · rw [kernel, indicator_of_mem hx, indicator_of_mem (h.mp hx)]
    unfold rawKernel
    rw [show π - x - y = π - y - x by ring]
    congr 1
    ring
  · rw [kernel, indicator_of_notMem hx, indicator_of_notMem (mt h.mpr hx)]

private lemma kernel_off {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) (π / 2)) (y : ℝ) :
    kernel (x, y) = 0 :=
  indicator_of_notMem (fun hy : (x, y) ∈ triangle => hx hy.1) _

private lemma third_mem {x y : ℝ} (h : (x, y) ∈ triangle) : π - x - y ∈ Ioo (0 : ℝ) (π / 2) := by
  obtain ⟨hx, hy, hxy⟩ := h
  exact ⟨by linarith [hx.2, hy.2], by linarith⟩

private lemma sin_half_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (π / 2)) : 0 < sin (x / 2) :=
  sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, pi_pos])

private lemma kernel_nonneg (p : ℝ × ℝ) : 0 ≤ kernel p := by
  by_cases h : p ∈ triangle
  · rw [kernel, indicator_of_mem h]
    unfold rawKernel
    exact inv_nonneg.mpr (by
      have hx := sin_half_pos h.1
      have hy := sin_half_pos h.2.1
      have hz := sin_half_pos (third_mem h)
      positivity)
  · simp [kernel, h]

private lemma slice_iff {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) (π / 2)) :
    (x, y) ∈ triangle ↔ y ∈ Ioo (π / 2 - x) (π / 2) := by
  change (x ∈ Ioo 0 (π / 2) ∧ y ∈ Ioo 0 (π / 2) ∧ (π / 2) < x + y) ↔ _
  constructor
  · rintro ⟨_, hy, hxy⟩
    exact ⟨by linarith, hy.2⟩
  · intro hy
    exact ⟨hx, ⟨by linarith [hy.1, hx.2], hy.2⟩, by linarith [hy.1]⟩

private lemma kernel_slice {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (π / 2)) (y : ℝ) :
    kernel (x, y) = (Ioo (π / 2 - x) (π / 2)).indicator (rawKernel x) y := by
  by_cases hy : y ∈ Ioo (π / 2 - x) (π / 2)
  · simp only [indicator_of_mem hy, kernel, indicator_of_mem ((slice_iff hx).mpr hy)]
  · simp only [indicator_of_notMem hy, kernel, indicator_of_notMem (mt (slice_iff hx).mp hy)]

private lemma rawKernel_continuousOn {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (π / 2)) :
    ContinuousOn (rawKernel x) (Icc (π / 2 - x) (π / 2)) := by
  unfold rawKernel
  refine ContinuousOn.inv₀ (by fun_prop) ?_
  intro y hy
  have hyₛ : 0 < sin (y / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hy.1, hx.2]) (by linarith [hy.2, pi_pos])
  have hzₛ : 0 < sin ((π - x - y) / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hx.2, hy.2]) (by linarith [hy.1, pi_pos])
  exact ne_of_gt (by have := sin_half_pos hx; positivity)

private lemma integral_kernel_slice {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (π / 2)) (w : ℝ → ℝ) :
    (∫ y, w y * kernel (x, y)) = ∫ y in (π / 2 - x)..(π / 2), w y * rawKernel x y := by
  rw [integral_of_le (by linarith [hx.1]), integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_indicator measurableSet_Ioo]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  change w y * kernel (x, y) = _
  rw [kernel_slice hx]
  by_cases hy : y ∈ Ioo (π / 2 - x) (π / 2)
  · simp only [indicator_of_mem hy]
  · simp only [indicator_of_notMem hy, mul_zero]

private def cotHalf (y : ℝ) : ℝ := cos (y / 2) / sin (y / 2)

private lemma rawKernel_eq_cot {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) (π / 2))
    (hy : y ∈ Icc (π / 2 - x) (π / 2)) :
    rawKernel x y = (cotHalf y + cotHalf (π - x - y)) / (2 * sin x) := by
  let z := π - x - y
  have hxₛ := sin_half_pos hx
  have hyₛ : 0 < sin (y / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hy.1, hx.2]) (by linarith [hy.2, pi_pos])
  have hzₛ : 0 < sin (z / 2) := by
    dsimp [z]
    exact sin_pos_of_pos_of_lt_pi (by linarith [hx.2, hy.2]) (by linarith [hy.1, pi_pos])
  have hcos : 0 < cos (x / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩
  have hadd : cos (y / 2) * sin (z / 2) + cos (z / 2) * sin (y / 2) = cos (x / 2) := by
    rw [mul_comm (cos (y / 2)), ← sin_add, show z / 2 + y / 2 = π / 2 - x / 2 by dsimp [z]; ring,
      sin_pi_div_two_sub]
  have hsin : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    rw [← sin_two_mul, show 2 * (x / 2) = x by ring]
  change (4 * sin (x / 2) * sin (y / 2) * sin (z / 2))⁻¹ =
    (cotHalf y + cotHalf z) / (2 * sin x)
  rw [hsin]
  have hsum : cotHalf y + cotHalf z = cos (x / 2) / (sin (y / 2) * sin (z / 2)) := by
    rw [← hadd]
    unfold cotHalf
    field_simp [hyₛ.ne', hzₛ.ne']
  rw [hsum]
  field_simp [hxₛ.ne', hyₛ.ne', hzₛ.ne', hcos.ne']
  ring

private lemma integral_slice_comp_reflection (x : ℝ) (w : ℝ → ℝ) :
    (∫ y in (π / 2 - x)..(π / 2), w (π - x - y)) = ∫ y in (π / 2 - x)..(π / 2), w y := by
  rw [integral_comp_sub_left, show π - x - π / 2 = π / 2 - x by ring,
    show π - x - (π / 2 - x) = π / 2 by ring]

private lemma integral_kernel_marginal {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (π / 2)) :
    (∫ y, kernel (x, y)) = g x := by
  have hab : π / 2 - x ≤ (π / 2) := by linarith [hx.1]
  have hpos : ∀ y ∈ uIcc (π / 2 - x) (π / 2), 0 < sin (y / 2) := by
    rw [uIcc_of_le hab]
    intro y hy
    exact sin_pos_of_pos_of_lt_pi (by linarith [hy.1, hx.2]) (by linarith [hy.2, pi_pos])
  have hc : IntervalIntegrable cotHalf volume (π / 2 - x) (π / 2) :=
    (ContinuousOn.div (by fun_prop : ContinuousOn (fun y : ℝ => cos (y / 2)) _)
      (by fun_prop : ContinuousOn (fun y : ℝ => sin (y / 2)) _)
      (fun y hy => (hpos y hy).ne')).intervalIntegrable
  have hc' : IntervalIntegrable (fun y => cotHalf (π - x - y)) volume (π / 2 - x) (π / 2) := by
    convert (hc.comp_sub_left (π - x)).symm using 1 <;> ring
  have hFTC : (∫ y in (π / 2 - x)..(π / 2), cotHalf y) =
      2 * log (sin (π / 2 / 2)) - 2 * log (sin ((π / 2 - x) / 2)) := by
    refine integral_eq_sub_of_hasDerivAt (f := fun y => 2 * log (sin (y / 2))) ?_ hc
    intro y hy
    have hd := (((hasDerivAt_id y).div_const 2).sin.log (hpos y hy).ne').const_mul 2
    change HasDerivAt (fun t => 2 * log (sin (t / 2)))
      (2 * (cos (y / 2) * (1 / 2) / sin (y / 2))) y at hd
    have he : 2 * (cos (y / 2) * (1 / 2) / sin (y / 2)) = cotHalf y := by
      unfold cotHalf
      ring
    simpa only [he] using hd
  have hstart : log 2 + 2 * log (sin (π / 2 / 2)) = 0 := by
    have hs : 0 < sin (π / 2 / 2) :=
      hpos (π / 2) (by rw [uIcc_of_le hab]; exact ⟨hab, le_rfl⟩)
    have h := log_mul (show (2 : ℝ) ≠ 0 by norm_num) (pow_ne_zero 2 hs.ne')
    rw [two_sin_half_sq, cos_pi_div_two, sub_zero, log_one, log_pow] at h
    simpa using h.symm
  have hlog : log (1 - sin x) = log 2 + 2 * log (sin ((π / 2 - x) / 2)) := by
    have hs := hpos (π / 2 - x) (by rw [uIcc_of_le hab]; exact ⟨le_rfl, hab⟩)
    rw [← half_pi_kernel_log x, log_mul (by norm_num) (pow_ne_zero 2 hs.ne'), log_pow]
    norm_num
  have hcValue : (∫ y in (π / 2 - x)..(π / 2), cotHalf y) = -log (1 - sin x) := by
    rw [hFTC, hlog]
    linarith only [hstart]
  have hm := integral_kernel_slice hx (fun _ => 1)
  simp only [one_mul] at hm
  have heq : EqOn (rawKernel x) (fun y => (cotHalf y + cotHalf (π - x - y)) / (2 * sin x))
      (uIcc (π / 2 - x) (π / 2)) := by
    rw [uIcc_of_le hab]
    exact fun _ => rawKernel_eq_cot hx
  rw [hm, intervalIntegral.integral_congr heq, intervalIntegral.integral_div,
    intervalIntegral.integral_add hc hc', integral_slice_comp_reflection, hcValue,
    ← two_mul, mul_div_mul_left _ _ two_ne_zero, g]

private lemma kernel_integrable : Integrable kernel (volume.prod volume) := by
  apply (integrable_prod_iff kernel_measurable.aestronglyMeasurable).mpr
  constructor
  · refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Ioo (0 : ℝ) (π / 2)
    · have hcont := rawKernel_continuousOn hx
      have h : IntegrableOn (rawKernel x) (Icc (π / 2 - x) (π / 2)) := hcont.integrableOn_Icc
      apply ((integrable_indicator_iff (μ := volume) measurableSet_Ioo).mpr
        (h.mono_set Ioo_subset_Icc_self)).congr
      exact Filter.Eventually.of_forall fun y => (kernel_slice hx y).symm
    · simp [kernel_off hx]
  · have hg := (intervalIntegrable_iff_integrableOn_Ioo_of_le half_pi_pos.le).mp g_integrable
    apply ((integrable_indicator_iff (μ := volume) measurableSet_Ioo).mpr hg).congr
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [Real.norm_of_nonneg (kernel_nonneg _)]
    by_cases hx : x ∈ Ioo (0 : ℝ) (π / 2)
    · rw [indicator_of_mem hx, integral_kernel_marginal hx]
    · simp [indicator_of_notMem hx, kernel_off hx]

private lemma kernel_weight_integrable (w : ℝ × ℝ → ℝ) (hw : Measurable w)
    (hb : ∀ p ∈ triangle, ‖w p‖ ≤ (π / 2)) :
    Integrable (fun p => w p * kernel p) (volume.prod volume) := by
  refine (kernel_integrable.const_mul (π / 2)).mono (hw.mul kernel_measurable).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun p => ?_
  by_cases hp : p ∈ triangle
  · simpa only [norm_mul, Real.norm_of_nonneg half_pi_pos.le] using
      mul_le_mul_of_nonneg_right (hb p hp) (norm_nonneg (kernel p))
  · simp [kernel, hp]

private lemma integral_kernel_weight_marginal (w : ℝ → ℝ)
    (hw : Integrable (fun p : ℝ × ℝ => w p.1 * kernel p) (volume.prod volume)) :
    (∫ p, w p.1 * kernel p ∂(volume.prod volume)) = ∫ x in (0 : ℝ)..(π / 2), w x * g x := by
  rw [MeasureTheory.integral_prod _ hw, integral_of_le half_pi_pos.le, integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_indicator measurableSet_Ioo]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [MeasureTheory.integral_const_mul]
  by_cases hx : x ∈ Ioo (0 : ℝ) (π / 2)
  · rw [indicator_of_mem hx, integral_kernel_marginal hx]
  · simp [indicator_of_notMem hx, kernel_off hx]

private lemma rawKernel_reflect (x y : ℝ) :
    rawKernel x (π - x - y) = rawKernel x y := by
  unfold rawKernel
  rw [show π - x - (π - x - y) = y by ring]
  congr 1
  ring

private lemma half_moment :
    3 * (∫ x in (0 : ℝ)..(π / 2), x * g x) = π * ∫ x in (0 : ℝ)..(π / 2), g x := by
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  let X : ℝ × ℝ → ℝ := fun p => p.1 * kernel p
  let Y : ℝ × ℝ → ℝ := fun p => p.2 * kernel p
  let Z : ℝ × ℝ → ℝ := fun p => (π - p.1 - p.2) * kernel p
  have hX : Integrable X μ := kernel_weight_integrable Prod.fst measurable_fst
    (fun p hp => by rw [Real.norm_of_nonneg hp.1.1.le]; exact hp.1.2.le)
  have hY : Integrable Y μ := kernel_weight_integrable Prod.snd measurable_snd
    (fun p hp => by rw [Real.norm_of_nonneg hp.2.1.1.le]; exact hp.2.1.2.le)
  have hZ : Integrable Z μ :=
    kernel_weight_integrable (fun p => π - p.1 - p.2) (by fun_prop) (fun p hp => by
      have hz := third_mem hp
      change ‖π - p.1 - p.2‖ ≤ (π / 2)
      rw [Real.norm_of_nonneg hz.1.le]
      exact hz.2.le)
  have hXY : (∫ p, X p ∂μ) = ∫ p, Y p ∂μ := by
    rw [MeasureTheory.integral_prod _ hX, MeasureTheory.integral_prod_symm _ hY]
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    apply MeasureTheory.integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by simp only [X, Y, kernel_swap x y]
  have hZY : (∫ p, Z p ∂μ) = ∫ p, Y p ∂μ := by
    rw [MeasureTheory.integral_prod _ hZ, MeasureTheory.integral_prod _ hY]
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    dsimp [Y, Z]
    by_cases hx : x ∈ Ioo (0 : ℝ) (π / 2)
    · rw [integral_kernel_slice hx (fun y => π - x - y), integral_kernel_slice hx (fun y => y)]
      simpa only [rawKernel_reflect] using
        integral_slice_comp_reflection x (fun y => y * rawKernel x y)
    · simp [kernel_off hx]
  have hsum : (∫ p, π * kernel p ∂μ) =
      (∫ p, X p ∂μ) + (∫ p, Y p ∂μ) + (∫ p, Z p ∂μ) := by
    have h := hX.add hY
    change Integrable (fun p => X p + Y p) μ at h
    rw [← MeasureTheory.integral_add hX hY, ← MeasureTheory.integral_add h hZ]
    apply MeasureTheory.integral_congr_ae
    exact Filter.Eventually.of_forall fun p => by dsimp [X, Y, Z]; ring
  have hmass := integral_kernel_weight_marginal (fun _ => (1 : ℝ))
    (by simpa using kernel_integrable)
  simp only [one_mul] at hmass
  rw [MeasureTheory.integral_const_mul, hmass, hZY, ← hXY] at hsum
  rw [← integral_kernel_weight_marginal (fun x => x) hX]
  change 3 * (∫ p, X p ∂μ) = _
  linarith

end

end OMA.S_mo_403395

open OMA.S_mo_403395 in
theorem OMA.solution : type_of% @OMA.S_mo_403395.main := by
  have hf (x : ℝ) : f x = -(x * g x) := by unfold f g; ring
  have hreflect (x : ℝ) : f (π - x) = -((π - x) * g x) := by
    rw [hf]
    simp only [g, sin_pi_sub]
  have hLeft : IntervalIntegrable (fun x => x * g x) volume 0 (π / 2) :=
    g_integrable.continuousOn_mul continuous_id.continuousOn
  have hRight : IntervalIntegrable (fun x => (π - x) * g x) volume 0 (π / 2) :=
    g_integrable.continuousOn_mul (by fun_prop)
  have hfLeft : IntervalIntegrable f volume 0 (π / 2) := by
    rw [funext hf]
    exact hLeft.neg
  have hfRight : IntervalIntegrable f volume (π / 2) π := by
    have hc : IntervalIntegrable (fun x => f (π - x)) volume 0 (π / 2) := by
      rw [funext hreflect]
      exact hRight.neg
    have h := (hc.comp_sub_left π).symm
    simpa only [sub_zero, sub_sub_cancel, show π - (π / 2) = (π / 2) by ring] using h
  have hReflectIntegral :
      (∫ x in (π / 2)..π, f x) = ∫ x in (0 : ℝ)..(π / 2), f (π - x) := by
    rw [integral_comp_sub_left, sub_zero, show π - π / 2 = π / 2 by ring]
  have hSum :
      (∫ x in (0 : ℝ)..(π / 2), x * g x) + (∫ x in (0 : ℝ)..(π / 2), (π - x) * g x) =
        π * ∫ x in (0 : ℝ)..(π / 2), g x := by
    rw [← intervalIntegral.integral_add hLeft hRight, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  change (∫ x in (0 : ℝ)..π, f x) = 3 * ∫ x in (0 : ℝ)..(π / 2), f x
  rw [← integral_add_adjacent_intervals hfLeft hfRight, hReflectIntegral]
  simp only [hreflect, hf, intervalIntegral.integral_neg]
  linarith [half_moment]
