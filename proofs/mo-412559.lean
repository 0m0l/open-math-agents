import OMAStatements.S_mo_412559

namespace OMA.S_mo_412559

open Set Filter Metric
open scoped Topology

private noncomputable def H (z : ℂ) : ℂ :=
  (z + (1 / 5 : ℝ)) / (1 + (1 / 5 : ℝ) * z)

private noncomputable def K (z : ℂ) : ℂ :=
  (z - (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ) * z)

private theorem nsmall {z : ℂ} (hz : ‖z‖ < 11 / 10) :
    ‖(1 / 5 : ℂ) * z‖ < (11 / 50 : ℝ) := by
  have ha : ‖(1 / 5 : ℂ)‖ = (1 / 5 : ℝ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.norm_real]
    norm_num
  rw [norm_mul, ha]
  linarith

private theorem denom_ne {z : ℂ} (hz : ‖z‖ < 2) :
    1 + (1 / 5 : ℂ) * z ≠ 0 := by
  intro h
  have he : (1 / 5 : ℂ) * z = -1 := eq_neg_of_add_eq_zero_right h
  have hnorm : ‖(1 / 5 : ℂ)‖ = (1 / 5 : ℝ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.norm_real]
    norm_num
  have hs : ‖(1 / 5 : ℂ) * z‖ = 1 := by rw [he, norm_neg, norm_one]
  rw [norm_mul, hnorm] at hs
  linarith

private theorem H_analytic : AnalyticOnNhd ℂ H {z | ‖z‖ < 2} := by
  intro z hz
  have ha : (((1 / 5 : ℝ) : ℂ)) = (1 / 5 : ℂ) := by push_cast; rfl
  unfold H
  rw [ha]
  exact (analyticAt_id.add analyticAt_const).div
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) (denom_ne hz)

private theorem H_inj : InjOn H {z | ‖z‖ < 2} := by
  intro z hz w hw h
  have ha : (((1 / 5 : ℝ) : ℂ)) = (1 / 5 : ℂ) := by push_cast; rfl
  unfold H at h
  rw [ha] at h
  have hh := (div_eq_div_iff (denom_ne hz) (denom_ne hw)).mp h
  linear_combination (25 / 24 : ℂ) * hh

private theorem H_collar {z : ℂ} (hz1 : 1 ≤ ‖z‖) (hz2 : ‖z‖ < 11 / 10) :
    (‖H z‖ = 1 ↔ ‖z‖ = 1) ∧ (1 < ‖z‖ → 1 < ‖H z‖) ∧ ‖H z‖ < 9 / 5 := by
  have ha : (((1 / 5 : ℝ) : ℂ)) = (1 / 5 : ℂ) := by push_cast; rfl
  have hdiff :
      Complex.normSq (z + ((1 / 5 : ℝ) : ℂ)) -
      Complex.normSq (1 + ((1 / 5 : ℝ) : ℂ) * z) =
      (24 / 25 : ℝ) * (Complex.normSq z - 1) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
    ring
  have hd : 0 < Complex.normSq (1 + ((1 / 5 : ℝ) : ℂ) * z) := by
    rw [ha]
    exact Complex.normSq_pos.mpr (denom_ne (by linarith))
  have hn : ‖H z‖ ^ 2 = Complex.normSq (z + ((1 / 5 : ℝ) : ℂ)) /
      Complex.normSq (1 + ((1 / 5 : ℝ) : ℂ) * z) := by
    rw [← Complex.normSq_eq_norm_sq, H, Complex.normSq_div]
  rw [show Complex.normSq z = ‖z‖ ^ 2 from Complex.normSq_eq_norm_sq z] at hdiff
  have heq : ‖H z‖ ^ 2 = 1 ↔ ‖z‖ ^ 2 = 1 := by
    rw [hn, div_eq_iff hd.ne']
    constructor <;> intro h <;> linarith
  have hlt : 1 < ‖z‖ → 1 < ‖H z‖ := by
    intro h
    have hsq : 1 < ‖z‖ ^ 2 := by nlinarith
    have hh : 1 < ‖H z‖ ^ 2 := by
      rw [hn, lt_div_iff₀ hd]
      linarith
    by_contra! hh'
    nlinarith [norm_nonneg (H z)]
  have hden : (39 / 50 : ℝ) < ‖1 + (1 / 5 : ℂ) * z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-(1 / 5 : ℂ) * z)
    have hh := nsmall hz2
    rw [neg_mul, norm_neg, norm_one, sub_neg_eq_add] at h
    linarith
  have hnum : ‖z + (1 / 5 : ℂ)‖ < (13 / 10 : ℝ) := by
    have h := norm_add_le z ((1 / 5 : ℝ) : ℂ)
    rw [← ha]
    norm_num [Complex.norm_real] at h
    rw [ha]
    linarith
  refine ⟨⟨?_, ?_⟩, hlt, ?_⟩
  · intro h
    have hs := heq.mp (by rw [h]; norm_num)
    nlinarith
  · intro h
    have hs := heq.mpr (by rw [h]; norm_num)
    nlinarith [norm_nonneg (H z)]
  · rw [H, ha, norm_div, div_lt_iff₀ (by linarith)]
    linarith

private theorem H_inverse {z : ℂ} (hz : ‖z‖ < 2) :
    (H z - (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ) * H z) = z := by
  have ha : (((1 / 5 : ℝ) : ℂ)) = (1 / 5 : ℂ) := by push_cast; rfl
  let a : ℂ := 1 / 5
  have h : 1 + a * z ≠ 0 := denom_ne hz
  simp only [H, ha, ← show a = (1 / 5 : ℂ) from rfl]
  set q := (z + a) / (1 + a * z)
  have hq : q * (1 + a * z) = z + a := div_mul_cancel₀ _ h
  have hu : 1 - a * q ≠ 0 := by
    intro e
    have em := congrArg (fun w : ℂ => w * (1 + a * z)) e
    have hc : (1 : ℂ) - a ^ 2 = 0 := by
      linear_combination em + a * hq
    norm_num [a] at hc
  apply (div_eq_iff hu).mpr
  apply (mul_right_inj' h).mp
  linear_combination (1 + a * z) * hq

private theorem neg_H_neg (z : ℂ) : -H (-z) = K z := by
  unfold H K
  rw [← neg_div, neg_add, neg_neg, mul_neg]
  simp only [sub_eq_add_neg]

private theorem K_analytic : AnalyticOnNhd ℂ K {z | ‖z‖ < 2} := by
  intro z hz
  rw [show K = (fun w => -H (-w)) from funext fun w => (neg_H_neg w).symm]
  exact ((H_analytic (-z) (show ‖-z‖ < 2 by rwa [norm_neg])).comp
    analyticAt_id.neg).neg

private theorem inner_band_bound {z : ℂ} (hz : z ∈ innerBand (1 / 20)) :
    ‖z‖ < 11 / 10 := by
  have h := hz.2
  linarith

private theorem inner_isCollar : IsCollar 2 1 (innerBand (1 / 20)) H := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, K, ?_, ?_⟩
  · intro z hz
    change ‖z‖ = 1 at hz
    exact (H_collar (by rw [hz]) (by rw [hz]; norm_num)).1.mpr hz
  · apply H_inj.mono
    intro z hz
    change ‖z‖ = 1 at hz
    change ‖z‖ < 2
    rw [hz]
    norm_num
  · intro w hw
    change ‖w‖ = 1 at hw
    have hneg : ‖-w‖ = 1 := by rwa [norm_neg]
    have hnorm : ‖H (-w)‖ = 1 :=
      (H_collar (by rw [hneg]) (by rw [hneg]; norm_num)).1.mpr hneg
    refine ⟨-H (-w), ?_, ?_⟩
    · change ‖-H (-w)‖ = 1
      rwa [norm_neg]
    · have hinv : K (H (-w)) = -w := H_inverse (by rw [hneg]; norm_num)
      rw [← neg_H_neg] at hinv
      exact neg_injective (by simpa only [neg_neg] using hinv)
  · intro z hz
    have hneq : ‖z‖ ≠ 1 := hz.2
    have hzgt : 1 < ‖z‖ := lt_of_le_of_ne hz.1.1 hneq.symm
    have h := H_collar hz.1.1 (inner_band_bound hz.1)
    exact ⟨h.2.1 hzgt, by linarith [h.2.2]⟩
  · exact H_analytic.mono fun z hz => show ‖z‖ < 2 by
      linarith [inner_band_bound hz]
  · apply K_analytic.mono
    rintro _ ⟨z, hz, rfl⟩
    change ‖H z‖ < 2
    linarith [(H_collar hz.1 (inner_band_bound hz)).2.2]
  · intro z hz
    exact H_inverse (by linarith [inner_band_bound hz])

private theorem outer_isCollar : IsCollar 2 2 (outerBand (1 / 20)) (fun z => 2 * z) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, analyticOnNhd_const.mul analyticOnNhd_id,
    (fun z => (1 / 2 : ℂ) * z), analyticOnNhd_const.mul analyticOnNhd_id, ?_⟩
  · intro z hz
    change ‖z‖ = 1 at hz
    change ‖(2 : ℂ) * z‖ = 2
    rw [norm_mul, Complex.norm_two, hz, mul_one]
  · intro z _ w _ h
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h
  · intro w hw
    change ‖w‖ = 2 at hw
    refine ⟨w / 2, ?_, ?_⟩
    · change ‖w / (2 : ℂ)‖ = 1
      rw [norm_div, Complex.norm_two, hw]
      norm_num
    · change (2 : ℂ) * (w / 2) = w
      ring
  · intro z hz
    have hzlo : 1 - (1 / 20 : ℝ) ≤ ‖z‖ := hz.1.1
    have hzhi : ‖z‖ ≤ 1 := hz.1.2
    have hneq : ‖z‖ ≠ 1 := hz.2
    change 1 < ‖(2 : ℂ) * z‖ ∧ ‖(2 : ℂ) * z‖ < 2
    rw [norm_mul, Complex.norm_two]
    constructor <;> linarith [lt_of_le_of_ne hzhi hneq]
  · intro z _
    change (1 / 2 : ℂ) * (2 * z) = z
    ring

private noncomputable def witness : MarkedAnnulus 2 where
  innerWidth := 1 / 20
  innerWidth_pos := by norm_num
  outerWidth := 1 / 20
  outerWidth_pos := by norm_num
  outerWidth_lt_one := by norm_num
  inner := H
  outer := fun z => 2 * z
  inner_collar := inner_isCollar
  outer_collar := outer_isCollar
  disjoint_collars := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, heq⟩
    have h := (H_collar hz.1 (inner_band_bound hz)).2.2
    have hwlo : 1 - (1 / 20 : ℝ) ≤ ‖w‖ := hw.1
    rw [← heq, norm_mul, Complex.norm_two] at h
    linarith

private def realAxisBall : Set ℂ := ball ((3 / 2 : ℝ) : ℂ) (1 / 2)

private theorem real_mem_ball {x : ℝ} (hlo : 1 < x) (hhi : x < 2) :
    (x : ℂ) ∈ realAxisBall := by
  rw [realAxisBall, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_lt]
  constructor <;> linarith

private theorem ball_subset_annulus : realAxisBall ⊆ openAnnulus 2 := by
  intro z hz
  have hd : ‖z - ((3 / 2 : ℝ) : ℂ)‖ < (1 / 2 : ℝ) := by
    simpa only [realAxisBall, mem_ball, dist_eq_norm] using hz
  have hup := norm_le_insert' z ((3 / 2 : ℝ) : ℂ)
  have hlo := norm_sub_norm_le ((3 / 2 : ℝ) : ℂ) z
  rw [norm_sub_rev] at hlo
  push_cast at hd
  norm_num [Complex.norm_real] at hup hlo
  exact ⟨by linarith, by linarith⟩

private theorem open_normBand (lo hi : ℝ) : IsOpen {z : ℂ | lo < ‖z‖ ∧ ‖z‖ < hi} :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private theorem outer_identity {F : ℂ → ℂ} {b : ℂ} {d : ℝ} (hd : 0 < d)
    (hF : AnalyticOnNhd ℂ F (openAnnulus 2))
    (hEq : ∀ z ∈ outerBand d, F (2 * z) = b * z) :
    EqOn F (fun w => (b / 2) * w) realAxisBall := by
  let x : ℝ := (max 1 (2 * (1 - d)) + 2) / 2
  have hmax : max 1 (2 * (1 - d)) < (2 : ℝ) := max_lt (by norm_num) (by linarith)
  have hxlo : 1 < x := by dsimp [x]; linarith [le_max_left (1 : ℝ) (2 * (1 - d))]
  have hxhi : x < 2 := by dsimp [x]; linarith
  have hxd : 2 * (1 - d) < x := by dsimp [x]; linarith [le_max_right (1 : ℝ) (2 * (1 - d))]
  have hxnorm : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  apply (hF.mono ball_subset_annulus).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const.mul analyticOnNhd_id) isPreconnected_ball (real_mem_ball hxlo hxhi)
  have hnhds : ∀ᶠ w : ℂ in 𝓝 (x : ℂ), (2 * (1 - d)) < ‖w‖ ∧ ‖w‖ < 2 :=
    (open_normBand _ _).mem_nhds (show 2 * (1 - d) < ‖(x : ℂ)‖ ∧ ‖(x : ℂ)‖ < 2 by
      rw [hxnorm]
      exact ⟨hxd, hxhi⟩)
  filter_upwards [hnhds] with w hw
  have hz : w / (2 : ℂ) ∈ outerBand d := by
    change 1 - d ≤ ‖w / (2 : ℂ)‖ ∧ ‖w / (2 : ℂ)‖ ≤ 1
    rw [norm_div, Complex.norm_two]
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  calc
    F w = F (2 * (w / 2)) := by congr 1; ring
    _ = b * (w / 2) := hEq _ hz
    _ = (b / 2) * w := by ring

private theorem inner_obstruction {F : ℂ → ℂ} {s c : ℂ} {d : ℝ} (hd : 0 < d)
    (hs : s ≠ 0) (hF : EqOn F (fun w => s * w) realAxisBall)
    (hEq : ∀ z ∈ innerBand d, F (H z) = c * z) : False := by
  let x : ℝ := (1 + min (11 / 10) (1 + d)) / 2
  have hmin : (1 : ℝ) < min (11 / 10) (1 + d) := lt_min (by norm_num) (by linarith)
  have hxlo : 1 < x := by dsimp [x]; linarith
  have hxhi : x < 11 / 10 := by dsimp [x]; linarith [min_le_left (11 / 10 : ℝ) (1 + d)]
  have hxd : x < 1 + d := by dsimp [x]; linarith [min_le_right (11 / 10 : ℝ) (1 + d)]
  have hxnorm : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hHx : H (x : ℂ) ∈ realAxisBall := by
    have heq : H (x : ℂ) = (((x + 1 / 5) / (1 + 1 / 5 * x) : ℝ) : ℂ) := by
      simp only [H, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one]
    have hden : 0 < 1 + (1 / 5 : ℝ) * x := by linarith
    rw [heq]
    apply real_mem_ball
    · rw [lt_div_iff₀ hden]
      linarith
    · rw [div_lt_iff₀ hden]
      linarith
  have hstrip : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), 1 < ‖z‖ ∧ ‖z‖ < 1 + d :=
    (open_normBand _ _).mem_nhds (show 1 < ‖(x : ℂ)‖ ∧ ‖(x : ℂ)‖ < 1 + d by
      rw [hxnorm]
      exact ⟨hxlo, hxd⟩)
  have hcont : ContinuousAt H (x : ℂ) := (H_analytic (x : ℂ) (by
    change ‖(x : ℂ)‖ < 2
    rw [hxnorm]
    linarith)).continuousAt
  have himage : ∀ᶠ z in 𝓝 (x : ℂ), H z ∈ realAxisBall :=
    hcont (isOpen_ball.mem_nhds hHx)
  have hevent : (fun z => s * H z) =ᶠ[𝓝 (x : ℂ)] (fun z => c * z) := by
    filter_upwards [hstrip, himage] with z hz hhz
    exact (hF hhz).symm.trans (hEq z ⟨hz.1.le, hz.2.le⟩)
  have han : AnalyticOnNhd ℂ (fun z => s * H z) (ball (0 : ℂ) 2) :=
    analyticOnNhd_const.mul (H_analytic.mono fun z hz => by
      change ‖z‖ < 2
      simpa only [mem_ball, dist_zero_right] using hz)
  have hxball : (x : ℂ) ∈ ball (0 : ℂ) 2 := by
    rw [mem_ball, dist_zero_right, hxnorm]
    linarith
  have hid := han.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const.mul analyticOnNhd_id) isPreconnected_ball hxball hevent
  have hzero := hid (show (0 : ℂ) ∈ ball (0 : ℂ) 2 from mem_ball_self (by norm_num))
  have hH0 : H (0 : ℂ) ≠ 0 := by
    simp [H]
  exact (mul_ne_zero hs hH0) (by simpa only [mul_zero] using hzero)

private theorem no_concentric_equiv (S : ℝ) (hS : 1 < S) (B : MarkedAnnulus S)
    (hB : Concentric B) (h : CollarEquivalent witness B) : False := by
  obtain ⟨c, b, _, hb, hi, ho⟩ := hB
  obtain ⟨F, G, _, _, _, _, _, _, _, hF, _, d, hd, _, _, hdi, hdo, hFi, hFo⟩ := h
  have hOuter : ∀ z ∈ outerBand d, F (2 * z) = b * z := by
    intro z hz
    exact (hFo hz).trans (ho (show z ∈ outerBand B.outerWidth by
      exact ⟨by linarith [hz.1], hz.2⟩))
  have hInner : ∀ z ∈ innerBand d, F (H z) = c * z := by
    intro z hz
    exact (hFi hz).trans (hi (show z ∈ innerBand B.innerWidth by
      exact ⟨hz.1, by linarith [hz.2]⟩))
  have hbne : b ≠ 0 := by
    intro he
    rw [he, norm_zero] at hb
    linarith
  exact inner_obstruction hd (div_ne_zero hbne (by norm_num)) (outer_identity hd hF hOuter) hInner

end OMA.S_mo_412559

open OMA.S_mo_412559 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412559.main) := by
  intro h
  obtain ⟨S, hS, B, hB, hEq⟩ := h 2 (by norm_num) witness
  exact no_concentric_equiv S hS B hB hEq
