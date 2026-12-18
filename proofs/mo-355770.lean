import OMAStatements.S_mo_355770

-- Adapted from the Apache-2.0 open batch PR #191666 by xor2k.
open OMA.S_mo_355770
open Set MeasureTheory

namespace OMA.Mo355770

noncomputable def shift (z : ℂ) : ℂ := (2 * z + 1) / (2 + z)

noncomputable def unshift (z : ℂ) : ℂ := -shift (-z)

lemma disk_iff (z : ℂ) : z ∈ D ↔ ‖z‖ ≤ 1 := by
  simp [D, Metric.mem_closedBall, dist_zero_right]

lemma denominator {z : ℂ} (hz : z ∈ D) : 2 + z ≠ 0 := by
  intro he
  have hr := congrArg Complex.re he
  have hb := Complex.abs_re_le_norm z
  have hn := (disk_iff z).mp hz
  simp at hr
  have hl := (abs_le.mp hb).1
  linarith

lemma shift_maps : MapsTo shift D D := by
  intro z hz
  have hn := (disk_iff z).mp hz
  have hs : Complex.normSq z ≤ 1 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg z]
  have hp := Complex.normSq_pos.mpr (denominator hz)
  have he : Complex.normSq (2 * z + 1) ≤ Complex.normSq (2 + z) := by
    simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im] at hs ⊢
    nlinarith
  have ht : Complex.normSq (shift z) ≤ 1 := by
    rw [shift, Complex.normSq_div, div_le_iff₀ hp]
    simpa using he
  rw [← Complex.sq_norm] at ht
  exact (disk_iff _).mpr (by nlinarith [norm_nonneg (shift z)])

lemma neg_disk {z : ℂ} (hz : z ∈ D) : -z ∈ D := by
  simpa only [disk_iff, norm_neg] using hz

lemma unshift_maps : MapsTo unshift D D := by
  intro z hz
  exact neg_disk (shift_maps (neg_disk hz))

lemma unshift_shift {z : ℂ} (hz : z ∈ D) : unshift (shift z) = z := by
  have h₁ := denominator hz
  have h₂ := denominator (neg_disk (shift_maps hz))
  change 2 + -shift z ≠ 0 at h₂
  unfold unshift
  rw [shift, ← neg_div, div_eq_iff h₂]
  unfold shift
  field_simp [h₁]
  ring

lemma shift_unshift {z : ℂ} (hz : z ∈ D) : shift (unshift z) = z := by
  have he := congrArg Neg.neg (unshift_shift (neg_disk hz))
  simpa [unshift] using he

lemma smooth_shift : ContDiffOn ℝ ⊤ shift D := by
  have hs : ContDiffOn ℂ ⊤ shift D :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn.div
      (contDiff_const.add contDiff_id).contDiffOn (fun _ hz => denominator hz)
  exact hs.restrict_scalars ℝ

lemma smooth_unshift : ContDiffOn ℝ ⊤ unshift D := by
  exact (smooth_shift.comp contDiff_id.neg.contDiffOn (fun _ hz => neg_disk hz)).neg

lemma shift_diffeo : IsDiffeoDisk shift := by
  refine ⟨shift_maps, ?_, ?_, smooth_shift, unshift, unshift_maps,
    fun _ hz => unshift_shift hz, fun _ hz => shift_unshift hz, smooth_unshift⟩
  · intro x hx y hy he
    simpa [unshift_shift hx, unshift_shift hy] using congrArg unshift he
  · intro y hy
    exact ⟨unshift y, unshift_maps hy, shift_unshift hy⟩

lemma shift_re_pos {z : ℂ} (hz : z ∈ D) (hr : -(1 / 2 : ℝ) < z.re) :
    0 < (shift z).re := by
  have hp := Complex.normSq_pos.mpr (denominator hz)
  have h₁ : 0 < 2 * z.re + 1 := by linarith
  have h₂ : 0 < 2 + z.re := by linarith
  unfold shift
  rw [Complex.div_re]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  exact add_pos_of_pos_of_nonneg (div_pos (mul_pos h₁ h₂) hp)
    (div_nonneg (by nlinarith [sq_nonneg z.im]) hp.le)

def rightHalf : Set ℂ := D ∩ {z | 0 < z.re}

def leftHalf : Set ℂ := D ∩ {z | z.re < 0}

def region : Set ℂ := D ∩ {z | -(1 / 2 : ℝ) < z.re}

def extra : Set ℂ := Metric.ball 0 1 ∩ ({z | -(1 / 2 : ℝ) < z.re} ∩ {z | z.re < 0})

lemma right_measurable : MeasurableSet rightHalf :=
  (Metric.isClosed_closedBall : IsClosed D).measurableSet.inter
    (isOpen_lt continuous_const Complex.continuous_re).measurableSet

lemma left_measurable : MeasurableSet leftHalf :=
  (Metric.isClosed_closedBall : IsClosed D).measurableSet.inter
    (isOpen_lt Complex.continuous_re continuous_const).measurableSet

lemma half_volume : volume leftHalf = volume rightHalf := by
  have he : leftHalf = -rightHalf := by
    ext z
    rw [Set.mem_neg]
    simp [leftHalf, rightHalf, disk_iff, Complex.neg_re]
  rw [he, Measure.measure_neg]

lemma extra_open : IsOpen extra :=
  (Metric.isOpen_ball : IsOpen (Metric.ball (0 : ℂ) 1)).inter
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))

lemma extra_nonempty : extra.Nonempty := by
  refine ⟨((- (1 / 4) : ℝ) : ℂ), ?_⟩
  norm_num [extra, Metric.mem_ball, dist_zero_right, Complex.norm_real]

lemma right_extra_subset : rightHalf ∪ extra ⊆ region := by
  rintro z (hz | hz)
  · refine ⟨hz.1, ?_⟩
    change -(1 / 2 : ℝ) < z.re
    have hr : 0 < z.re := hz.2
    linarith
  · exact ⟨Metric.ball_subset_closedBall hz.1, hz.2.1⟩

lemma region_volume : volume rightHalf < volume region := by
  have hd : Disjoint rightHalf extra := by
    rw [Set.disjoint_left]
    intro z hz he
    exact (not_lt_of_ge (le_of_lt (show 0 < z.re from hz.2))) he.2.2
  have hf : volume rightHalf ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (show rightHalf ⊆ D from inter_subset_left))
      (isCompact_closedBall (0 : ℂ) 1).measure_lt_top)
  have he := extra_open.measure_pos volume extra_nonempty
  calc
    volume rightHalf < volume rightHalf + volume extra := ENNReal.lt_add_right hf he.ne'
    _ = volume (rightHalf ∪ extra) := (measure_union hd extra_open.measurableSet).symm
    _ ≤ volume region := measure_mono right_extra_subset

lemma region_connected : IsPreconnected region := by
  exact ((convex_closedBall (0 : ℂ) 1).inter
    ((convex_Ioi (-(1 / 2 : ℝ))).linear_preimage Complex.reCLM.toLinearMap)).isPreconnected

lemma sign_on_region {h : ℂ → ℝ} (hc : ContinuousOn h D)
    (hi : InjOn (fun z => h z • shift z) D) :
    (∀ z ∈ region, 0 < h z) ∨ (∀ z ∈ region, h z < 0) := by
  have hD : region ⊆ D := inter_subset_left
  have hzero : (0 : ℂ) ∈ D := (disk_iff _).mpr (by simp)
  obtain ⟨p, hp, hpz⟩ := shift_diffeo.2.2.1 hzero
  have hn : ∀ z ∈ region, h z ≠ 0 := by
    intro z hz he
    have hz' : z = p := hi (hD hz) hp (by simp [he, hpz])
    have hr := shift_re_pos (hD hz) hz.2
    simp [hz', hpz] at hr
  have hord := isPreconnected_iff_ordConnected.mp
    (region_connected.image h (hc.mono hD))
  by_cases hpos : ∀ z ∈ region, 0 < h z
  · exact Or.inl hpos
  · obtain ⟨z, hz⟩ := not_forall.mp hpos
    obtain ⟨hz, hzpos⟩ := Classical.not_imp.mp hz
    right
    intro w hw
    by_contra hneg
    have hmem : (0 : ℝ) ∈ Icc (h z) (h w) :=
      ⟨le_of_not_gt hzpos, le_of_not_gt hneg⟩
    obtain ⟨u, hu, huz⟩ := hord.out (mem_image_of_mem h hz) (mem_image_of_mem h hw) hmem
    exact hn u hu huz

end OMA.Mo355770

open OMA.Mo355770

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355770.main) := by
  intro hall
  obtain ⟨h, hs, hd, ha⟩ := hall shift shift_diffeo
  rcases sign_on_region hs.continuousOn hd.2.1 with hpos | hneg
  · have hsub : region ⊆ D ∩ (fun z => h z • shift z) ⁻¹' rightHalf := by
      intro z hz
      refine ⟨hz.1, hd.1 hz.1, ?_⟩
      change 0 < (h z • shift z).re
      rw [Complex.smul_re, smul_eq_mul]
      exact mul_pos (hpos z hz) (shift_re_pos hz.1 hz.2)
    have hle := measure_mono (μ := volume) hsub
    rw [ha rightHalf right_measurable inter_subset_left] at hle
    exact (not_le_of_gt region_volume) hle
  · have hsub : region ⊆ D ∩ (fun z => h z • shift z) ⁻¹' leftHalf := by
      intro z hz
      refine ⟨hz.1, hd.1 hz.1, ?_⟩
      change (h z • shift z).re < 0
      rw [Complex.smul_re, smul_eq_mul]
      exact mul_neg_of_neg_of_pos (hneg z hz) (shift_re_pos hz.1 hz.2)
    have hle := measure_mono (μ := volume) hsub
    rw [ha leftHalf left_measurable inter_subset_left, half_volume] at hle
    exact (not_le_of_gt region_volume) hle
