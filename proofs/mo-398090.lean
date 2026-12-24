import OMAStatements.S_mo_398090

noncomputable section
open Set Real Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal
namespace OMA.S_mo_398090

private def axis : V := EuclideanSpace.single 0 1
private def gap (x : E) : ℝ := 1 - ‖x‖ ^ 2
private def wave (s : ℝ) : ℝ := s ^ 2 * sin s⁻¹
private def waveSlope (s : ℝ) : ℝ := 2 * s * sin s⁻¹ - cos s⁻¹
private def field (x : E) : V := wave (gap x) • axis
private def angle (θ : ℝ) (n : ℕ) : ℝ := θ + (n + 1 : ℕ) * (2 * π)
private def radial (θ : ℝ) (n : ℕ) : ℝ := sqrt (1 - (angle θ n)⁻¹)
private def cut (k t : ℝ) : ℝ := smoothTransition (k * t - 1) * wave t
private def speed (n : ℕ) : ℝ := (n : ℝ) + 2
private def testMap (n : ℕ) (x : E) : V := cut (speed n) (gap x) • axis
private def density (p : ℝ) (z : E →L[ℝ] V) : ℝ := (max 108 (matrixSq z)) ^ (p / 2)

private lemma norm_axis : ‖axis‖ = 1 := by simp [axis]
private lemma gap_smooth : ContDiff ℝ ∞ gap := contDiff_const.sub (contDiff_norm_sq ℝ)
private lemma gap_deriv (x : E) : HasFDerivAt gap (-(2 • innerSL ℝ x)) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1

private lemma gap_bounds {x : E} (hx : x ∈ ball 0 1) : 0 < gap x ∧ gap x ≤ 1 := by
  have : ‖x‖ < 1 := by simpa using hx
  unfold gap; constructor <;> nlinarith [norm_nonneg x]

private lemma wave_smooth {t : ℝ} (ht : t ≠ 0) : ContDiffAt ℝ ∞ wave t :=
  (contDiffAt_id.pow 2).mul (Real.contDiff_sin.contDiffAt.comp t (contDiffAt_id.inv ht))

private lemma wave_deriv {t : ℝ} (ht : t ≠ 0) : HasDerivAt wave (waveSlope t) t := by
  convert! ((hasDerivAt_id t).pow 2).mul ((Real.hasDerivAt_sin _).comp t (hasDerivAt_inv ht)) using 1
  simp [waveSlope]; field_simp; ring

private lemma abs_wave (t : ℝ) : |wave t| ≤ t ^ 2 := by
  rw [wave, abs_mul, abs_of_nonneg (sq_nonneg t)]
  exact mul_le_of_le_one_right (sq_nonneg t) (Real.abs_sin_le_one _)

private lemma slope_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : |waveSlope t| ≤ 3 :=
  (abs_sub _ _).trans (by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * t)]
    nlinarith [Real.abs_cos_le_one t⁻¹, Real.abs_sin_le_one t⁻¹])

private lemma field_smooth {x : E} (hx : x ∈ ball 0 1) : ContDiffAt ℝ ∞ field x :=
  ((wave_smooth (gap_bounds hx).1.ne').comp x gap_smooth.contDiffAt).smul contDiffAt_const

private lemma field_deriv {x : E} (hx : x ∈ ball 0 1) :
    HasFDerivAt field ((waveSlope (gap x) • (-(2 • innerSL ℝ x))).smulRight axis) x :=
  ((wave_deriv (gap_bounds hx).1.ne').comp_hasFDerivAt x (gap_deriv x)).smul_const axis

private lemma field_grad_bound {x : E} (hx : x ∈ ball 0 1) : ‖fderiv ℝ field x‖ ≤ 6 := by
  have hs := slope_bound (gap_bounds hx).1.le (gap_bounds hx).2
  have hx' : ‖x‖ < 1 := by simpa using hx
  rw [(field_deriv hx).fderiv, ContinuousLinearMap.norm_smulRight_apply, norm_axis, mul_one,
    norm_smul, Real.norm_eq_abs, norm_neg, show (2 • innerSL ℝ x) = (2 : ℝ) • innerSL ℝ x by simp [two_smul],
    norm_smul, innerSL_apply_norm]
  norm_num; nlinarith [norm_nonneg x]

private lemma no_gradient_limit {x : E} (hx : ‖x‖ = 1) :
    ¬ ∃ A : E →L[ℝ] V, Tendsto (fderiv ℝ field) (𝓝[ball 0 1] x) (𝓝 A) := by
  rintro ⟨A, hA⟩
  have eq_limit (θ : ℝ) (hθ : 0 ≤ θ) (hs : sin θ = 0) : A x = (2 * cos θ) • axis := by
    have rp (n : ℕ) : 0 ≤ radial θ n ∧ radial θ n < 1 ∧ radial θ n ^ 2 = 1 - (angle θ n)⁻¹ := by
      have ha : 1 < angle θ n := by unfold angle; push_cast; nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) n]
      have hpos : 0 < (angle θ n)⁻¹ := inv_pos.mpr (by linarith)
      have hlt : (angle θ n)⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
      have hsq := Real.sq_sqrt (by linarith : 0 ≤ 1 - (angle θ n)⁻¹)
      exact ⟨Real.sqrt_nonneg _, by dsimp [radial]; nlinarith [Real.sqrt_nonneg (1 - (angle θ n)⁻¹)], hsq⟩
    have rlim : Tendsto (radial θ) atTop (𝓝 1) := by
      have hn : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop := by
        simpa only [Nat.cast_add, Nat.cast_one] using tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
      have hA' : Tendsto (angle θ) atTop atTop :=
        tendsto_atTop_add_const_left atTop θ (hn.atTop_mul_const (by positivity : (0 : ℝ) < 2 * π))
      change Tendsto (fun n : ℕ ↦ sqrt (1 - (angle θ n)⁻¹)) atTop (𝓝 1)
      simpa only [sub_zero, Real.sqrt_one, Function.comp_def] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hA')).sqrt
    have rmem (n : ℕ) : radial θ n • x ∈ ball 0 1 := by
      simpa [mem_ball_zero_iff, norm_smul, hx, abs_of_nonneg (rp n).1] using (rp n).2.1
    have hpath : Tendsto (fun n : ℕ ↦ radial θ n • x) atTop (𝓝[ball 0 1] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using rlim.smul (tendsto_const_nhds (x := x)), .of_forall rmem⟩
    have h1 := (continuous_id.clm_apply (continuous_const (y := x))).continuousAt.tendsto.comp (hA.comp hpath)
    have h2 := (((tendsto_const_nhds (x := (2 : ℝ))).mul rlim).mul (tendsto_const_nhds (x := cos θ))).smul
      (tendsto_const_nhds (x := axis))
    refine tendsto_nhds_unique h1 (by
      simpa only [mul_one] using h2.congr fun n => by
        have hgap : gap (radial θ n • x) = (angle θ n)⁻¹ := by
          simp only [gap, norm_smul, Real.norm_eq_abs, abs_of_nonneg (rp n).1, hx, mul_one, (rp n).2.2]; ring
        have hw : waveSlope (gap (radial θ n • x)) = -cos θ := by
          simp only [waveSlope, hgap, inv_inv, angle, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, hs, mul_zero, zero_sub]
        dsimp only [Function.comp_def, id_eq]; rw [(field_deriv (rmem n)).fderiv, hw]
        simp [innerSL_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, hx,
          ContinuousLinearMap.smulRight_apply, smul_eq_mul, two_smul]
        congr 1; ring)
  have e := congrArg (fun v : V ↦ v 0) ((eq_limit 0 le_rfl Real.sin_zero).symm.trans (eq_limit π Real.pi_pos.le Real.sin_pi))
  norm_num [axis, PiLp.single_apply] at e

private lemma cut_smooth (k : ℝ) : ContDiff ℝ ∞ (cut k) := contDiff_iff_contDiffAt.mpr fun t => by
  rcases eq_or_ne t 0 with rfl | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hlt : ∀ᶠ s : ℝ in 𝓝 0, k * s - 1 < 0 :=
      ((continuous_const.mul continuous_id).sub continuous_const).continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [hlt] with s hs
    simp [cut, smoothTransition.zero_of_nonpos hs.le]
  · exact (smoothTransition.contDiffAt.comp t ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const)).mul (wave_smooth h)

private lemma cut_eq_near {t k : ℝ} (hk : 2 < k * t) : cut k =ᶠ[𝓝 t] wave := by
  have hlt : ∀ᶠ s : ℝ in 𝓝 t, (1 : ℝ) < k * s - 1 :=
    continuousAt_const.eventually_lt ((continuous_const.mul continuous_id).sub continuous_const).continuousAt (by linarith)
  filter_upwards [hlt] with y hy
  simp [cut, smoothTransition.one_of_one_le hy.le]

private lemma lp_vanish {α B : Type*} [MeasurableSpace α] [NormedAddCommGroup B]
    {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ} (hp : 0 < p) {F : ℕ → α → B} {C : ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) μ) (hb : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ C)
    (he : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, F n x = 0) :
    Tendsto (fun n ↦ eLpNorm (F n) (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
  have hlim := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x ↦ ‖F n x‖ ^ p) (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ C ^ p)
    (fun n ↦ ((hF n).norm.aemeasurable.pow_const _).aestronglyMeasurable) (integrable_const _)
    (fun n => (hb n).mono fun x h => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) h hp.le)
    (he.mono fun x hx => tendsto_const_nhds.congr' (hx.mono fun n hn => by simp [hn, hp.ne']))
  simp only [integral_zero] at hlim
  have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlim.rpow_const (p := p⁻¹) (Or.inr (inv_nonneg.mpr hp.le)))
  have eq (n : ℕ) := MemLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top (MemLp.of_bound (hF n) C (hb n))
  simp only [ENNReal.toReal_ofReal hp.le] at eq
  simpa only [eq, Function.comp_def, Real.zero_rpow (inv_ne_zero hp.ne'), ENNReal.ofReal_zero] using hh

private lemma field_sobolev {p : ℝ} (hp : 0 < p) : ZeroSobolev p field (fderiv ℝ field) := by
  let D := ball (0 : E) 1; let μ := volume.restrict D
  have hD : MeasurableSet D := measurableSet_ball
  let : IsFiniteMeasure μ := ⟨by change volume.restrict D univ < ⊤; rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hae : ∀ᵐ x ∂μ, x ∈ D := ae_restrict_mem hD
  have hU : AEStronglyMeasurable field μ :=
    ContinuousOn.aestronglyMeasurable (fun x hx => (field_smooth hx).continuousAt.continuousWithinAt) hD
  have hG : AEStronglyMeasurable (fderiv ℝ field) μ :=
    ContinuousOn.aestronglyMeasurable (fun x hx => ((field_smooth hx).continuousAt_fderiv (by norm_num)).continuousWithinAt) hD
  have hcont : Continuous (deriv smoothTransition) := smoothTransition.contDiff.continuous_deriv (by decide : 1 ≤ (∞ : ℕ∞ω))
  obtain ⟨b, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
    (continuous_abs.comp hcont).continuousOn
  let A := |deriv smoothTransition b|; have hA : 0 ≤ A := abs_nonneg _
  have hM : ∀ (k t : ℝ), 0 < k → 0 < t → t ≤ 1 → |deriv (cut k) t| ≤ 2 * A + 3 := fun k t hk ht ht' => by
    have hs := slope_bound ht.le ht'
    by_cases hlarge : 2 < k * t
    · rw [(cut_eq_near hlarge).deriv_eq, (wave_deriv ht.ne').deriv]; linarith
    · have hm : |deriv smoothTransition (k * t - 1)| ≤ A := hmax ⟨by nlinarith [mul_pos hk ht], by linarith⟩
      have hlin : HasDerivAt (fun y : ℝ ↦ k * y - 1) k t := by simpa using ((hasDerivAt_id t).const_mul k).sub_const 1
      have htheta : HasDerivAt smoothTransition (deriv smoothTransition (k * t - 1)) (k * t - 1) :=
        ((@smoothTransition.contDiff 1).differentiable (by norm_num) _).hasDerivAt
      have h : HasDerivAt (cut k) (deriv smoothTransition (k * t - 1) * k * wave t + smoothTransition (k * t - 1) * waveSlope t) t := by
        convert! ((htheta.comp t hlin).mul (wave_deriv ht.ne')) using 1
      rw [h.deriv]
      refine (abs_add_le ..).trans ?_
      simp only [abs_mul, abs_of_pos hk, abs_of_nonneg (smoothTransition.nonneg _)]
      have hw : k * |wave t| ≤ 2 := (mul_le_mul_of_nonneg_left (abs_wave t) hk.le).trans (by nlinarith)
      have he : |deriv smoothTransition (k * t - 1)| * k * |wave t| ≤ 2 * A := by
        rw [mul_assoc, mul_comm 2 A]; exact mul_le_mul hm hw (by positivity) hA
      have := mul_le_of_le_one_left (abs_nonneg (waveSlope t)) (smoothTransition.le_one (k * t - 1))
      linarith
  have htb : ∀ (n : ℕ) (x : E), x ∈ D → ‖testMap n x‖ ≤ 1 ∧ ‖field x‖ ≤ 1 ∧ ‖fderiv ℝ (testMap n) x‖ ≤ 2 * (2 * A + 3) := fun n x hx => by
    have hg := gap_bounds hx
    have hg2 : gap x ^ 2 ≤ 1 := by nlinarith
    have hx' : ‖x‖ ≤ 1 := (show ‖x‖ < 1 by simpa [D] using hx).le
    refine ⟨?_, by simpa [field, norm_smul, norm_axis] using (abs_wave (gap x)).trans hg2, ?_⟩
    · have hca : |cut (speed n) (gap x)| ≤ gap x ^ 2 := by
        rw [cut, abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)).trans (abs_wave _)
      simpa [testMap, norm_smul, norm_axis] using hca.trans hg2
    · have hd := (((cut_smooth (speed n)).differentiable (by norm_num) (gap x)).hasDerivAt.comp_hasFDerivAt x (gap_deriv x)).smul_const axis
      change ‖fderiv ℝ (fun y ↦ (cut (speed n) ∘ gap) y • axis) x‖ ≤ _
      rw [hd.fderiv, ContinuousLinearMap.norm_smulRight_apply, norm_axis, mul_one, norm_smul, Real.norm_eq_abs, norm_neg,
        show (2 • innerSL ℝ x) = (2 : ℝ) • innerSL ℝ x by simp [two_smul], norm_smul, innerSL_apply_norm]
      norm_num
      have hb := hM (speed n) (gap x) (by unfold speed; positivity) hg.1 hg.2
      nlinarith [norm_nonneg x]
  have hte : ∀ {x : E}, x ∈ D → ∀ᶠ n : ℕ in atTop, testMap n =ᶠ[𝓝 x] field := fun {x} hx => by
    have hsp : Tendsto speed atTop atTop :=
      tendsto_atTop_add_const_right atTop (2 : ℝ) (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) _ _)
    filter_upwards [(hsp.atTop_mul_const (gap_bounds hx).1).eventually_gt_atTop 2] with n hn
    exact ((cut_eq_near hn).comp_tendsto gap_smooth.continuous.continuousAt.tendsto).mono fun y hy => congrArg (· • axis) hy
  have hts (n : ℕ) : ContDiff ℝ ∞ (testMap n) := ((cut_smooth _).comp gap_smooth).smul contDiff_const
  refine ⟨MemLp.of_bound hU 1 (hae.mono fun x hx ↦ (htb 0 x hx).2.1),
    MemLp.of_bound hG 6 (hae.mono fun x hx ↦ field_grad_bound hx), testMap, fun n => ?_, ?_, ?_⟩
  · let K := {x : E | 1 ≤ speed n * gap x}
    have hs : Function.support (testMap n) ⊆ K := fun x hx => by
      by_contra hn
      have hlt : speed n * gap x < 1 := lt_of_not_ge (show ¬ 1 ≤ speed n * gap x from hn)
      exact hx (by simp [testMap, cut, smoothTransition.zero_of_nonpos (by linarith : speed n * gap x - 1 ≤ 0)])
    have hi : K ⊆ D := fun x hx => by
      have hx' : 1 ≤ speed n * gap x := hx
      have hpos : 0 < gap x := by
        by_contra! hn; linarith [mul_nonpos_of_nonneg_of_nonpos (by unfold speed; positivity : 0 ≤ speed n) hn]
      simp only [D, mem_ball_zero_iff]; dsimp [gap] at hpos; nlinarith [norm_nonneg x]
    exact ⟨hts n, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) (hs.trans (hi.trans ball_subset_closedBall)),
      (closure_minimal hs (isClosed_le continuous_const (continuous_const.mul gap_smooth.continuous))).trans hi⟩
  · exact lp_vanish (μ := μ) hp (C := 2) (fun n => (hts n).continuous.aestronglyMeasurable.sub hU)
      (fun n => hae.mono fun x hx => (norm_sub_le ..).trans (by linarith [(htb n x hx).1, (htb n x hx).2.1]))
      (hae.mono fun x hx => (hte hx).mono fun n hn => sub_eq_zero.mpr hn.self_of_nhds)
  · exact lp_vanish (μ := μ) hp (C := 2 * (2 * A + 3) + 6)
      (fun n => ((hts n).continuous_fderiv (by norm_num)).aestronglyMeasurable.sub hG)
      (fun n => hae.mono fun x hx => (norm_sub_le ..).trans (add_le_add (htb n x hx).2.2 (field_grad_bound hx)))
      (hae.mono fun x hx => (hte hx).mono fun n hn => sub_eq_zero.mpr hn.fderiv_eq)

private lemma density_const {x : E} (hx : x ∈ ball 0 1) (p : ℝ) : density p (fderiv ℝ field x) = (108 : ℝ) ^ (p / 2) := by
  have hsum : matrixSq (fderiv ℝ field x) ≤ 108 := (Finset.sum_le_sum fun i _ => by
    have h := (fderiv ℝ field x).le_opNorm (EuclideanSpace.single i 1)
    have hone : ‖(EuclideanSpace.single i 1 : E)‖ = 1 := by simp
    rw [hone, mul_one] at h
    have hb := field_grad_bound hx; nlinarith [norm_nonneg ((fderiv ℝ field x) (EuclideanSpace.single i 1))] :
    matrixSq (fderiv ℝ field x) ≤ ∑ _i : Fin 3, (36 : ℝ)).trans (by norm_num)
  simp [density, max_eq_left hsum]

private lemma sol : type_of% @OMA.S_mo_398090.main := by
  intro p hp
  have hpos : 0 < p := by linarith
  have hbd := frontier_ball (0 : E) (one_ne_zero : (1 : ℝ) ≠ 0)
  have hsn (z : E →L[ℝ] V) : 0 ≤ matrixSq z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨density p, field, ?_, ?_, ?_, ?_, fun x hx => (field_smooth hx).contDiffWithinAt, ?_, field_sobolev hpos, ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.max (continuous_finsetSum _ fun i _ =>
      ((continuous_id.clm_apply (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))).norm).pow 2)).rpow_const fun _ => Or.inr (by linarith)
  · let cols : (E →L[ℝ] V) →ₗ[ℝ] PiLp 2 (fun _ : Fin 3 ↦ V) :=
      ⟨⟨fun z => WithLp.toLp 2 fun i => z (EuclideanSpace.single i 1), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have hnp (z : E →L[ℝ] V) : matrixSq z ^ (p / 2) = ‖cols z‖ ^ p := by
      have h : ‖cols z‖ ^ 2 = matrixSq z := PiLp.norm_sq_eq_of_L2 _ _
      rw [← h, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    have hmax (z : E →L[ℝ] V) : density p z = max ((108 : ℝ) ^ (p / 2)) (‖cols z‖ ^ p) := by
      rw [← hnp]; rcases le_total 108 (matrixSq z) with h | h
      · rw [density, max_eq_right h, max_eq_right (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 108) h (by linarith))]
      · rw [density, max_eq_left h, max_eq_left (Real.rpow_le_rpow (hsn z) h (by linarith))]
    rw [show density p = _ from funext hmax]
    refine (convexOn_const _ convex_univ).sup ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have h := norm_add_le (a • cols x) (b • cols y)
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb] at h
    exact (by rw [map_add, map_smul, map_smul]; exact Real.rpow_le_rpow (norm_nonneg _) h hpos.le :
      ‖cols (a • x + b • y)‖ ^ p ≤ (a * ‖cols x‖ + b * ‖cols y‖) ^ p).trans
      ((convexOn_rpow hp).2 (norm_nonneg _) (norm_nonneg _) ha hb hab)
  · refine ⟨1, (108 : ℝ) ^ (p / 2), zero_lt_one, Real.rpow_pos_of_pos (by norm_num) _, fun z => ⟨by
      simpa [density] using Real.rpow_le_rpow (hsn z) (le_max_right ..) (by linarith), by
      rw [density, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 108) (by linarith [hsn z])]
      exact Real.rpow_le_rpow (le_trans (by norm_num : (0 : ℝ) ≤ 108) (le_max_left ..)) (max_le (by linarith [hsn z]) (by linarith [hsn z])) (by linarith)⟩⟩
  · have hw : Continuous wave := continuous_iff_continuousAt.mpr fun t => by
      rcases eq_or_ne t 0 with rfl | e
      · have hlim := squeeze_zero (fun s => abs_nonneg (wave s)) abs_wave (by simpa using (continuousAt_id (x := (0 : ℝ))).tendsto.pow 2)
        simpa [ContinuousAt, wave] using tendsto_zero_iff_norm_tendsto_zero.mpr (hlim : Tendsto (fun s => ‖wave s‖) (𝓝 0) (𝓝 0))
      · exact (wave_smooth e).continuousAt
    exact (hw.comp gap_smooth.continuous).smul continuous_const
  · rw [hbd]; intro x hx; simp [field, gap, wave, mem_sphere_zero_iff_norm.mp hx]
  · unfold energy
    rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_ball).mono fun x hx => by rw [density_const hx]),
      lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  · intro _ G _
    exact lintegral_mono_ae ((ae_restrict_mem measurableSet_ball).mono fun x hx => ENNReal.ofReal_le_ofReal (by
      rw [density_const hx]; exact Real.rpow_le_rpow (by norm_num) (le_max_left 108 _) (by linarith)))
  · rw [hbd]
    let proj : E → ℝ × ℝ := fun x => (x 0, x 1)
    have hl : LipschitzWith 1 proj := fun x y => by
      simpa [proj, Prod.edist_eq] using max_le (PiLp.edist_apply_le x y 0) (PiLp.edist_apply_le x y 1)
    have cover : ball (0 : ℝ × ℝ) (1 / 2) ⊆ proj '' sphere (0 : E) 1 := fun z hz => by
      have habs : |z.1| < 1 / 2 ∧ |z.2| < 1 / 2 := by simpa [Prod.norm_def, max_lt_iff] using hz
      have ha := abs_lt.mp habs.1; have hb := abs_lt.mp habs.2
      have hq : 0 ≤ 1 - z.1 ^ 2 - z.2 ^ 2 := by nlinarith
      let x : E := WithLp.toLp 2 ![z.1, z.2, sqrt (1 - z.1 ^ 2 - z.2 ^ 2)]
      refine ⟨x, ?_, by simp [proj, x]⟩
      have e : ‖x‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [x, Fin.sum_univ_succ, Real.sq_sqrt hq]
      simp only [mem_sphere_zero_iff_norm]; nlinarith [norm_nonneg x]
    have hpos' : 0 < (μH[2] : Measure (ℝ × ℝ)) (ball 0 (1 / 2)) := by
      rw [MeasureTheory.hausdorffMeasure_prod_real]; exact measure_ball_pos volume _ (by norm_num)
    exact hpos'.trans_le ((measure_mono (μ := (μH[2] : Measure (ℝ × ℝ))) cover).trans
      (by simpa using hl.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2) (sphere (0 : E) 1)))
  · rw [hbd]; rintro x hx H hH ⟨A, hA⟩
    refine no_gradient_limit (mem_sphere_zero_iff_norm.mp hx) ⟨A, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp hA (ε / 2) (by linarith)
    refine ⟨δ, hδ, fun y hy hxy => ?_⟩
    obtain ⟨η, hη, he⟩ := Metric.continuousAt_iff.mp ((field_smooth hy).continuousAt_fderiv (by norm_num)) (ε / 2) (by linarith)
    obtain ⟨z, hz, hzu⟩ := (Measure.dense_of_ae (μ := volume) (ae_imp_of_ae_restrict hH)).exists_mem_open
      ((isOpen_ball.inter isOpen_ball).inter isOpen_ball) ⟨y, ⟨hy, hxy⟩, mem_ball_self hη⟩
    have h2 := hb hzu.1.1 hzu.1.2; rw [hz hzu.1.1] at h2
    calc dist (fderiv ℝ field y) A ≤ dist (fderiv ℝ field y) (fderiv ℝ field z) + dist (fderiv ℝ field z) A := dist_triangle _ _ _
      _ < ε := by rw [dist_comm (fderiv ℝ field y)]; linarith [he hzu.2]

end OMA.S_mo_398090

theorem OMA.solution : type_of% @OMA.S_mo_398090.main := OMA.S_mo_398090.sol
