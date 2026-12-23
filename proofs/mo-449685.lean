import OMAStatements.S_mo_449685
/- Crux. For every d : ℕ with 1 ≤ d, every E : Set (Space (d + 1)), and
every chart : InnerGraph E 0, there are real C ≥ 0 and ε > 0 such that
for every real r with 0 < r < ε,
  |excess E r - 2 * (d + 1) *
    (∫ z in Metric.ball (0 : Space d) 1,
      ‖z‖ * chart.height (r • (‖z‖⁻¹ • z))) / r| ≤ C * r ^ 3.
-/

open OMA.S_mo_449685
open MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Pointwise Topology Asymptotics ContDiff

noncomputable section

private def unitDirection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (x : V) : V :=
  ‖x‖⁻¹ • x

private theorem measurable_unitDirection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] :
    Measurable (unitDirection : V → V) := by
  unfold unitDirection
  fun_prop

private theorem norm_unitDirection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : V} (hx : x ≠ 0) : ‖unitDirection x‖ = 1 := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [unitDirection, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']

private theorem unitDirection_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : V) {a : ℝ} (ha : 0 < a) : unitDirection (a • x) = unitDirection x := by
  rw [unitDirection, unitDirection, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
    mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

private theorem map_unitDirection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V]
    (μ : Measure V) [μ.IsAddHaarMeasure] :
    (Module.finrank ℝ V : ℝ≥0∞) •
      (μ.restrict (ball (0 : V) 1)).map unitDirection = μ.toSphere.map Subtype.val := by
  ext s hs
  rw [Measure.smul_apply, Measure.map_apply measurable_unitDirection hs,
    Measure.restrict_apply (measurable_unitDirection hs),
    Measure.map_apply measurable_subtype_coe hs, μ.toSphere_apply' (measurable_subtype_coe hs)]
  congr 1
  rw [← measure_sdiff_null (measure_singleton (0 : V))]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨hx, hb⟩, hzero⟩
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hzero
    refine ⟨‖x‖, ⟨hn, mem_ball_zero_iff.mp hb⟩, unitDirection x, ?_, ?_⟩
    · exact ⟨⟨unitDirection x, mem_sphere_zero_iff_norm.mpr (norm_unitDirection hzero)⟩, hx, rfl⟩
    · change ‖x‖ • unitDirection x = x
      rw [unitDirection, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  · rintro ⟨a, ⟨ha, ha'⟩, _, ⟨u, hu, rfl⟩, rfl⟩
    have hn : ‖(u : V)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change unitDirection (a • (u : V)) ∈ s
      rw [unitDirection_smul _ ha, unitDirection, hn, inv_one, one_smul]
      exact hu
    · simpa [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ha, hn] using ha'
    · exact smul_ne_zero ha.ne' (norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero))

private theorem integral_toSphere_eq_ball {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V]
    (μ : Measure V) [μ.IsAddHaarMeasure] {F : V → ℝ} (hF : Measurable F) :
    (∫ u : sphere (0 : V) 1, F u ∂μ.toSphere) = (Module.finrank ℝ V : ℝ) *
      ∫ x in ball (0 : V) 1, F (unitDirection x) ∂μ := by
  rw [← (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map,
    ← map_unitDirection μ, integral_smul_measure,
    integral_map measurable_unitDirection.aemeasurable hF.aestronglyMeasurable]
  simp

private def sphereIsometry {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : V ≃ₗᵢ[ℝ] V) : sphere (0 : V) 1 ≃ₜ sphere (0 : V) 1 :=
  e.toHomeomorph.subtype fun x => by
    simp only [LinearIsometryEquiv.coe_toHomeomorph, mem_sphere_zero_iff_norm, e.norm_map]

private theorem sphereIsometry_preserves {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (e : V ≃ₗᵢ[ℝ] V) :
    MeasurePreserving (sphereIsometry e) (volume : Measure V).toSphere volume.toSphere := by
  let es := sphereIsometry e
  refine ⟨es.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply es.continuous.measurable hs, Measure.toSphere_apply' volume (es.continuous.measurable hs),
    Measure.toSphere_apply' volume hs]
  congr 1
  rw [← e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding
    (Ioo (0 : ℝ) 1 • (Subtype.val '' s))]
  congr 1
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨r, hr, e u, ⟨es u, hu, rfl⟩, (e.map_smul r (u : V)).symm⟩
  · intro hx
    change e x ∈ (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) at hx
    rcases hx with ⟨r, hr, _, ⟨u, hu, rfl⟩, hx⟩
    refine ⟨r, hr, e.symm u, ⟨es.symm u, ?_, rfl⟩, e.injective ?_⟩
    · show es (es.symm u) ∈ s
      simpa using hu
    · change e (r • e.symm (u : V)) = e x
      rw [e.map_smul, e.apply_symm_apply]
      exact hx

private def splitLast (d : ℕ) : Space (d + 1) ≃ᵐ (Space d × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm.trans <|
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)).trans <|
  (MeasurableEquiv.prodComm (α := ℝ) (β := Fin d → ℝ)).trans <|
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).prodCongr (MeasurableEquiv.refl ℝ)

private theorem splitLast_apply {d : ℕ} (x : Space (d + 1)) :
    splitLast d x = (horizontal x, x (Fin.last d)) := by
  simp [splitLast, horizontal, Fin.succAbove_last, MeasurableEquiv.piFinSuccAbove,
    MeasurableEquiv.prodCongr, MeasurableEquiv.prodComm, Fin.init_def]

private theorem splitLast_preserves (d : ℕ) :
    MeasurePreserving (splitLast d) := by
  unfold splitLast
  refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).trans <|
    (volume_preserving_piFinSuccAbove _ _).trans <| ?_
  have hs : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := Fin d → ℝ)) :=
    Measure.measurePreserving_swap
  refine hs.trans ?_
  exact MeasurePreserving.prod (PiLp.volume_preserving_toLp _) (MeasurePreserving.id _)

private theorem splitLast_norm_sq {d : ℕ} (x : Space (d + 1)) :
    ‖x‖ ^ 2 = ‖(splitLast d x).1‖ ^ 2 + (splitLast d x).2 ^ 2 := by
  rw [splitLast_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_castSucc]
  simp [horizontal, Real.norm_eq_abs, sq_abs]
private theorem height_lipschitz {d : ℕ} {h : Space d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hh : ContDiffOn ℝ ∞ h (ball 0 δ)) (ht : fderiv ℝ h 0 = 0) :
    ∃ K > 0, ∃ ε ∈ Ioo 0 δ, ∀ r ∈ Ioo 0 ε, ∀ x y : Space d,
      ‖x‖ ≤ r → ‖y‖ ≤ r → |h x - h y| ≤ K * r * ‖x - y‖ := by
  have h0 : (0 : Space d) ∈ ball 0 δ := mem_ball_self hδ
  have hc : ContDiffAt ℝ ∞ h 0 := hh.contDiffAt (isOpen_ball.mem_nhds h0)
  have hd : DifferentiableAt ℝ (fderiv ℝ h) 0 :=
    (hc.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt (by norm_num)
  have hb := hd.hasFDerivAt.isBigO_sub
  rw [ht] at hb
  obtain ⟨K, hK, hbound⟩ := hb.exists_pos
  obtain ⟨η, hη, hηb⟩ := Metric.mem_nhds_iff.mp hbound.bound
  let ε := min δ η
  have hε : 0 < ε := lt_min hδ hη
  refine ⟨K, hK, ε / 2, ⟨by positivity, ?_⟩, ?_⟩
  · have hεδ : ε ≤ δ := min_le_left _ _
    linarith
  intro r hr x y hx hy
  have hrε : r < ε := by linarith [hr.2]
  have hrδ := hrε.trans_le (min_le_left δ η)
  have hrη := hrε.trans_le (min_le_right δ η)
  have hest : ∀ z ∈ closedBall (0 : Space d) r, ‖fderiv ℝ h z‖ ≤ K * r := by
    intro z hz
    have hzr : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
    have hzη : z ∈ ball 0 η := mem_ball_zero_iff.mpr (hzr.trans_lt hrη)
    have hzB := hηb hzη
    simp only [sub_zero] at hzB
    exact hzB.trans (mul_le_mul_of_nonneg_left hzr hK.le)
  have hdiff : ∀ z ∈ closedBall (0 : Space d) r, DifferentiableAt ℝ h z := by
    intro z hz
    have hzr := mem_closedBall_zero_iff.mp hz
    exact (hh.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hzr.trans_lt hrδ)))).differentiableAt (by simp)
  simpa [Real.norm_eq_abs, norm_sub_rev] using
    (convex_closedBall (0 : Space d) r).norm_image_sub_le_of_norm_fderiv_le
      hdiff hest (mem_closedBall_zero_iff.mpr hy) (mem_closedBall_zero_iff.mpr hx)

private def sliceRadius (a t : ℝ) : ℝ := Real.sqrt (a ^ 2 + t ^ 2)

private theorem sliceRadius_sq (a t : ℝ) : sliceRadius a t ^ 2 = a ^ 2 + t ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem left_le_sliceRadius {a t : ℝ} (ha : 0 ≤ a) : a ≤ sliceRadius a t := by
  have hN : 0 ≤ sliceRadius a t := Real.sqrt_nonneg _
  nlinarith [sliceRadius_sq a t, sq_nonneg t]

private theorem abs_le_sliceRadius (a t : ℝ) : |t| ≤ sliceRadius a t := by
  have hN : 0 ≤ sliceRadius a t := Real.sqrt_nonneg _
  have ht := abs_nonneg t
  nlinarith [sliceRadius_sq a t, sq_abs t, sq_nonneg a]

private theorem sliceRadius_lipschitz (a t u : ℝ) :
    |sliceRadius a t - sliceRadius a u| ≤ |t - u| := by
  set N := sliceRadius a t
  set M := sliceRadius a u
  have hNM : 0 ≤ N + M := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rcases eq_or_lt_of_le hNM with hzero | hpos
  · have hN : 0 ≤ N := Real.sqrt_nonneg _
    have hM : 0 ≤ M := Real.sqrt_nonneg _
    have : N = M := by linarith
    rw [this, sub_self, abs_zero]
    exact abs_nonneg _
  · apply le_of_mul_le_mul_right _ hpos
    calc
      |N - M| * (N + M) = |(N - M) * (N + M)| := by rw [abs_mul, abs_of_nonneg hNM]
      _ = |(t - u) * (t + u)| := by
        congr 1
        nlinarith [sliceRadius_sq a t, sliceRadius_sq a u]
      _ ≤ |t - u| * (N + M) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_add_le t u).trans (add_le_add
          (abs_le_sliceRadius _ _) (abs_le_sliceRadius _ _))) (abs_nonneg _)

private theorem sliceRadius_zero {a : ℝ} (ha : 0 ≤ a) : sliceRadius a 0 = a := by
  simp [sliceRadius, Real.sqrt_sq ha]

private theorem sliceRadius_sub_le {a t : ℝ} (ha : 0 < a) :
    sliceRadius a t - a ≤ t ^ 2 / a := by
  have haN := left_le_sliceRadius (t := t) ha.le
  apply (le_div_iff₀ ha).2
  calc
    (sliceRadius a t - a) * a ≤ (sliceRadius a t - a) * (sliceRadius a t + a) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr haN)
    _ = t ^ 2 := by nlinarith [sliceRadius_sq a t]

private def sliceThreshold {d : ℕ} (h : Space d → ℝ) (r : ℝ) (z : Space d) (t : ℝ) : ℝ :=
  (sliceRadius ‖z‖ t / r) * h ((r / sliceRadius ‖z‖ t) • z)

private theorem threshold_bound {d : ℕ} {h : Space d → ℝ} {K r : ℝ} (hK : 0 ≤ K)
    (hr : 0 < r) (h0 : h 0 = 0)
    (hl : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → |h x - h y| ≤ K * r * ‖x - y‖)
    {z : Space d} (hz : z ≠ 0) (t : ℝ) :
    |sliceThreshold h r z t| ≤ K * r * sliceRadius ‖z‖ t := by
  have hz' := norm_pos_iff.mpr hz
  have hNz := left_le_sliceRadius (t := t) hz'.le
  have hN := hz'.trans_le hNz
  have hscale : ‖(r / sliceRadius ‖z‖ t) • z‖ ≤ r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hN), div_mul_eq_mul_div,
      div_le_iff₀ hN]
    exact mul_le_mul_of_nonneg_left hNz hr.le
  specialize hl ((r / sliceRadius ‖z‖ t) • z) 0 hscale (by simpa using hr.le)
  rw [h0, sub_zero, sub_zero] at hl
  rw [sliceThreshold, abs_mul, abs_of_pos (div_pos hN hr)]
  calc
    sliceRadius ‖z‖ t / r * |h ((r / sliceRadius ‖z‖ t) • z)| ≤
        sliceRadius ‖z‖ t / r * (K * r * r) :=
      mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left hscale (mul_nonneg hK hr.le)))
        (div_nonneg hN.le hr.le)
    _ = _ := by field_simp

private theorem threshold_diff_bound {d : ℕ} {h : Space d → ℝ} {K r : ℝ} (hK : 0 ≤ K)
    (hr : 0 < r) (h0 : h 0 = 0)
    (hl : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → |h x - h y| ≤ K * r * ‖x - y‖)
    {z : Space d} (hz : z ≠ 0) (t u : ℝ) :
    |sliceThreshold h r z t - sliceThreshold h r z u| ≤
      2 * K * r * |sliceRadius ‖z‖ t - sliceRadius ‖z‖ u| := by
  let a := ‖z‖
  let N := sliceRadius a t
  let M := sliceRadius a u
  have ha : 0 < a := norm_pos_iff.mpr hz
  have haN : a ≤ N := left_le_sliceRadius ha.le
  have haM : a ≤ M := left_le_sliceRadius ha.le
  have hN := ha.trans_le haN
  have hM := ha.trans_le haM
  let x := (r / N) • z
  let y := (r / M) • z
  have hscale : ∀ b : ℝ, a ≤ b → ‖(r / b) • z‖ ≤ r := by
    intro b hb
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr (ha.trans_le hb)),
      div_mul_eq_mul_div, div_le_iff₀ (ha.trans_le hb)]
    exact mul_le_mul_of_nonneg_left hb hr.le
  have hx : ‖x‖ ≤ r := hscale N haN
  have hy : ‖y‖ ≤ r := hscale M haM
  have hxh : |h x| ≤ K * r * r := by
    have hh := hl x 0 hx (by simpa using hr.le)
    rw [h0, sub_zero, sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hx (mul_nonneg hK hr.le))
  have hxy : ‖x - y‖ ≤ r * |N - M| / M := by
    change ‖(r / N) • z - (r / M) • z‖ ≤ _
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have heq : r / N - r / M = -(r * (N - M)) / (M * N) := by
      field_simp
      ring
    rw [heq, abs_div, abs_neg, abs_mul, abs_of_pos hr, abs_of_pos (mul_pos hM hN)]
    calc
      r * |N - M| / (M * N) * a ≤ r * |N - M| / (M * N) * N :=
        mul_le_mul_of_nonneg_left haN (by positivity)
      _ = _ := by field_simp
  have hadd : N / r * h x - M / r * h y = (N - M) / r * h x + M / r * (h x - h y) := by ring
  change |N / r * h x - M / r * h y| ≤ _
  rw [hadd]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_div, abs_of_pos hr, abs_of_pos (div_pos hM hr)]
  calc
    |N - M| / r * |h x| + M / r * |h x - h y| ≤
        |N - M| / r * (K * r * r) + M / r * (K * r * (r * |N - M| / M)) := by
      gcongr
      exact (hl x y hx hy).trans (mul_le_mul_of_nonneg_left hxy (mul_nonneg hK hr.le))
    _ = _ := by field_simp; ring

private theorem slice_zero_unique {d : ℕ} {h : Space d → ℝ} {K r : ℝ} (hK : 0 ≤ K)
    (hr : 0 < r) (hsmall : 2 * K * r < 1) (h0 : h 0 = 0)
    (hl : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → |h x - h y| ≤ K * r * ‖x - y‖)
    {z : Space d} (hz : z ≠ 0) :
    ({t : ℝ | t = sliceThreshold h r z t} : Set ℝ).Subsingleton := by
  intro t ht u hu
  change t = sliceThreshold h r z t at ht
  change u = sliceThreshold h r z u at hu
  have h := (threshold_diff_bound hK hr h0 hl hz t u).trans
    (mul_le_mul_of_nonneg_left (sliceRadius_lipschitz ‖z‖ t u) (by positivity))
  rw [← ht, ← hu] at h
  by_contra hne
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  nlinarith [mul_pos (sub_pos.mpr hsmall) hp]

private theorem slice_crossing {d : ℕ} {h : Space d → ℝ} {K r : ℝ} (hK : 0 ≤ K)
    (hr : 0 < r) (hsmall : 2 * K * r < 1) (h0 : h 0 = 0)
    (hl : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → |h x - h y| ≤ K * r * ‖x - y‖)
    {z : Space d} (hz : z ≠ 0) :
    ∃ b : ℝ, (∀ t, t ≤ sliceThreshold h r z t ↔ t ≤ b) ∧
      |b| ≤ 2 * K * r * ‖z‖ ∧
      |b - sliceThreshold h r z 0| ≤ 8 * K ^ 3 * r ^ 3 * ‖z‖ := by
  let a := ‖z‖
  let T := sliceThreshold h r z
  let F := fun t : ℝ => t - T t
  have ha : 0 < a := norm_pos_iff.mpr hz
  have hN (t : ℝ) : sliceRadius a t ≤ a + |t| := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    change sliceRadius a t ^ 2 ≤ _
    rw [sliceRadius_sq]
    nlinarith [sq_abs t, mul_nonneg ha.le (abs_nonneg t)]
  have hT (t : ℝ) : |T t| ≤ K * r * (a + |t|) :=
    (threshold_bound hK hr h0 hl hz t).trans (mul_le_mul_of_nonneg_left (hN t) (by positivity))
  have hLip (t u : ℝ) : |T t - T u| ≤ 2 * K * r * |t - u| :=
    (threshold_diff_bound hK hr h0 hl hz t u).trans (mul_le_mul_of_nonneg_left
      (sliceRadius_lipschitz a t u) (by positivity))
  have hFcont : Continuous F := by
    let L : ℝ≥0 := ⟨2 * K * r, by positivity⟩
    have hTL : LipschitzWith L T := LipschitzWith.of_dist_le_mul fun t u => by
      change dist (T t) (T u) ≤ (2 * K * r) * dist t u
      simpa only [Real.dist_eq] using hLip t u
    exact continuous_id.sub hTL.continuous
  have hFm : StrictMono F := by
    intro t u htu
    have hb := (abs_le.mp (hLip u t)).2
    rw [abs_of_pos (sub_pos.mpr htu)] at hb
    have hprod := mul_pos (sub_pos.mpr hsmall) (sub_pos.mpr htu)
    dsimp [F]
    nlinarith
  have hleft : F (-a) ≤ 0 := by
    have hb := (abs_le.mp (hT (-a))).1
    rw [abs_neg, abs_of_pos ha] at hb
    have hp := mul_pos (sub_pos.mpr hsmall) ha
    dsimp [F]
    linarith
  have hright : 0 ≤ F a := by
    have hb := (abs_le.mp (hT a)).2
    rw [abs_of_pos ha] at hb
    have hp := mul_pos (sub_pos.mpr hsmall) ha
    dsimp [F]
    linarith
  obtain ⟨b, hbmem, hb⟩ := intermediate_value_Icc (show -a ≤ a by linarith)
    hFcont.continuousOn (show 0 ∈ Icc (F (-a)) (F a) from ⟨hleft, hright⟩)
  have hbT : b = T b := sub_eq_zero.mp hb
  have hbr : |b| ≤ 2 * K * r * a := by
    have h₁ := hT b
    rw [← hbT] at h₁
    have h₂ := mul_le_mul_of_nonneg_right hsmall.le (abs_nonneg b)
    linarith
  refine ⟨b, ?_, hbr, ?_⟩
  · intro t
    change t ≤ T t ↔ t ≤ b
    rw [← sub_nonpos, ← show F t = t - T t from rfl, ← hb]
    exact hFm.le_iff_le
  have hbsq : b ^ 2 ≤ (2 * K * r * a) ^ 2 := by
    rw [← sq_abs b]
    gcongr
  have hdiff := threshold_diff_bound hK hr h0 hl hz b 0
  change |T b - T 0| ≤ 2 * K * r * |sliceRadius a b - sliceRadius a 0| at hdiff
  rw [← hbT, sliceRadius_zero ha.le, abs_of_nonneg (sub_nonneg.mpr (left_le_sliceRadius ha.le))] at hdiff
  calc
    |b - T 0| ≤ 2 * K * r * (sliceRadius a b - a) := hdiff
    _ ≤ 2 * K * r * (b ^ 2 / a) := mul_le_mul_of_nonneg_left (sliceRadius_sub_le ha) (by positivity)
    _ ≤ 2 * K * r * ((2 * K * r * a) ^ 2 / a) := by gcongr
    _ = _ := by field_simp; ring

private def signedBelow (a t : ℝ) : ℝ := if t ≤ a then 1 else -1

private theorem norm_signedBelow (a t : ℝ) : ‖signedBelow a t‖ = 1 := by
  unfold signedBelow
  split <;> simp

private theorem measurable_signedBelow {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => signedBelow (f x) (g x)) :=
  Measurable.ite (measurableSet_le hg hf) measurable_const measurable_const

private theorem integral_signedBelow (a b : ℝ) (hb : 0 ≤ b) :
    ∫ t in Ioo (-b) b, signedBelow a t = 2 * max (-b) (min a b) := by
  have hb' : -b ≤ b := by linarith
  have hA : (fun t => signedBelow a t) = fun t =>
      (Iic a).indicator (fun _ => (2 : ℝ)) t - 1 := by
    funext t
    by_cases ht : t ≤ a <;> norm_num [signedBelow, ht]
  haveI : IsFiniteMeasure (volume.restrict (Ioo (-b) b)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have hi : Integrable ((Iic a).indicator (fun _ => (2 : ℝ))) (volume.restrict (Ioo (-b) b)) :=
    (integrable_const _).indicator measurableSet_Iic
  rw [hA, integral_sub hi (integrable_const _), integral_indicator measurableSet_Iic,
    setIntegral_const, integral_const]
  simp only [measureReal_def, Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply_univ, smul_eq_mul]
  by_cases h₁ : a ≤ -b
  · have he : Iic a ∩ Ioo (-b) b = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact (not_lt_of_ge (ht.1.trans h₁)) ht.2.1
    rw [he, measure_empty, ENNReal.toReal_zero, max_eq_left (min_le_of_left_le h₁), Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ b - -b)]
    ring
  by_cases h₂ : b ≤ a
  · have he : Iic a ∩ Ioo (-b) b = Ioo (-b) b :=
      inter_eq_right.mpr fun _ ht => (ht.2.le.trans h₂)
    rw [he, min_eq_right h₂, max_eq_right hb', Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ b - -b)]
    ring
  · have he : Iic a ∩ Ioo (-b) b = Ioc (-b) a := by
      ext t
      constructor
      · exact fun ht => ⟨ht.2.1, ht.1⟩
      · exact fun ht => ⟨ht.2, ht.1, ht.2.trans_lt (lt_of_not_ge h₂)⟩
    rw [he, min_eq_left (le_of_not_ge h₂), max_eq_right (le_of_not_ge h₁), Real.volume_Ioc,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith : 0 ≤ b - -b),
      ENNReal.toReal_ofReal (sub_nonneg.mpr (le_of_not_ge h₁))]
    ring

private theorem abs_clip_sub_le (a b : ℝ) (hb : 0 ≤ b) :
    |max (-b) (min a b) - a| ≤ |a| := by
  rcases le_or_gt a (-b) with hl | hl
  · rw [max_eq_left (min_le_of_left_le hl), abs_of_nonneg (sub_nonneg.mpr hl),
      abs_of_nonpos (show a ≤ 0 by linarith)]
    linarith
  rcases le_or_gt a b with hu | hu
  · rw [min_eq_left hu, max_eq_right hl.le, sub_self, abs_zero]
    positivity
  · rw [min_eq_right hu.le, max_eq_right (show -b ≤ b by linarith),
      abs_of_nonpos (sub_nonpos.mpr hu.le), abs_of_nonneg (show 0 ≤ a by linarith)]
    linarith
private theorem even_height_taylor {d : ℕ} {h : Space d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hh : ContDiffOn ℝ ∞ h (ball 0 δ)) (h0 : h 0 = 0) (ht : fderiv ℝ h 0 = 0) :
    ∃ C ≥ 0, ∃ ε > 0, ∀ x : Space d, ‖x‖ < ε →
      |h x + h (-x) - iteratedFDeriv ℝ 2 h 0 (fun _ => x)| ≤ C * ‖x‖ ^ 4 := by
  have hc : ∀ x ∈ ball (0 : Space d) δ, ContDiffAt ℝ ∞ h x :=
    fun _ hx => hh.contDiffAt (isOpen_ball.mem_nhds hx)
  have hcont : ContinuousAt (iteratedFDeriv ℝ 4 h) 0 :=
    ((hc 0 (mem_ball_self hδ)).iteratedFDeriv_right (m := 0) (WithTop.coe_le_coe.mpr le_top)).continuousAt
  let M := ‖iteratedFDeriv ℝ 4 h 0‖ + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbound : ∀ᶠ x : Space d in 𝓝 0, ‖iteratedFDeriv ℝ 4 h x‖ < M :=
    hcont.norm.eventually_lt_const (by dsimp [M]; linarith)
  obtain ⟨η, hη, hb⟩ := Metric.mem_nhds_iff.mp hbound
  let ε := min δ η
  have hε : 0 < ε := lt_min hδ hη
  let R (x : Space d) : ℝ :=
    ∫ t : ℝ in 0..1, (1 - t) ^ 3 * iteratedFDeriv ℝ 4 h (t • x) (fun _ => x)
  have hseg : ∀ {x : Space d}, ‖x‖ < ε → ∀ t ∈ Icc (0 : ℝ) 1, ‖t • x‖ < ε := by
    intro x hx t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hx
  have hR : ∀ x : Space d, ‖x‖ < ε → |R x| ≤ M * ‖x‖ ^ 4 := by
    intro x hx
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ => (1 - t) ^ 3 * iteratedFDeriv ℝ 4 h (t • x) (fun _ => x))
      (a := 0) (b := 1) (C := M * ‖x‖ ^ 4) (fun t ht => ?_)
    · simpa [R, Real.norm_eq_abs] using h
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      simpa [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht
    have htb : t • x ∈ ball (0 : Space d) η :=
      mem_ball_zero_iff.mpr ((hseg hx t ht).trans_le (min_le_right δ η))
    have hN : ‖iteratedFDeriv ℝ 4 h (t • x)‖ ≤ M := (hb htb).le
    have hw : ‖(1 - t) ^ 3‖ ≤ 1 := by
      rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
    rw [norm_mul]
    calc
      ‖(1 - t) ^ 3‖ * ‖iteratedFDeriv ℝ 4 h (t • x) (fun _ => x)‖ ≤
          ‖iteratedFDeriv ℝ 4 h (t • x) (fun _ => x)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hw
      _ ≤ ‖iteratedFDeriv ℝ 4 h (t • x)‖ * ∏ _ : Fin 4, ‖x‖ :=
        (iteratedFDeriv ℝ 4 h (t • x)).le_opNorm _
      _ ≤ M * ‖x‖ ^ 4 := by
        simpa using mul_le_mul_of_nonneg_right hN (pow_nonneg (norm_nonneg x) 4)
  have hexpand : ∀ x : Space d, ‖x‖ < ε →
      h x = (iteratedFDeriv ℝ 2 h 0 (fun _ => x)) / 2 +
        (iteratedFDeriv ℝ 3 h 0 (fun _ => x)) / 6 + R x / 6 := by
    intro x hx
    have hTaylor := map_add_eq_sum_add_integral_iteratedFDeriv
      (f := h) (x := 0) (y := x) (n := 3) (fun t ht =>
        by simpa only [zero_add, ← Nat.cast_succ] using
          (hc _ (mem_ball_zero_iff.mpr ((hseg hx t ht).trans_le (min_le_left δ η)))).of_le
            (show ((4 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) from WithTop.coe_le_coe.mpr le_top))
    simpa [R, Finset.sum_range_succ, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, h0, ht,
      smul_eq_mul, Nat.factorial_succ, div_eq_inv_mul] using hTaylor
  have hsign (n : ℕ) (x : Space d) :
      iteratedFDeriv ℝ n h 0 (fun _ => -x) = (-1 : ℝ) ^ n * iteratedFDeriv ℝ n h 0 (fun _ => x) := by
    simpa [smul_eq_mul, Fintype.card_fin] using
      (iteratedFDeriv ℝ n h 0).map_smul_univ (fun _ => (-1 : ℝ)) (fun _ => x)
  refine ⟨M, hM, ε, hε, fun x hx => ?_⟩
  have hnx : ‖-x‖ < ε := by simpa using hx
  rw [hexpand x hx, hexpand (-x) hnx, hsign 2, hsign 3]
  have hEq :
      iteratedFDeriv ℝ 2 h 0 (fun _ => x) / 2 + iteratedFDeriv ℝ 3 h 0 (fun _ => x) / 6 + R x / 6 +
        ((-1 : ℝ) ^ 2 * iteratedFDeriv ℝ 2 h 0 (fun _ => x) / 2 +
          (-1 : ℝ) ^ 3 * iteratedFDeriv ℝ 3 h 0 (fun _ => x) / 6 + R (-x) / 6) -
        iteratedFDeriv ℝ 2 h 0 (fun _ => x) = (R x + R (-x)) / 6 := by ring
  rw [hEq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have hpos : 0 ≤ M * ‖x‖ ^ 4 := by positivity
  have hnegR : |R (-x)| ≤ M * ‖x‖ ^ 4 := by simpa using hR (-x) hnx
  linarith [(abs_add_le (R x) (R (-x))).trans (add_le_add (hR x hx) hnegR)]

private theorem horizontal_smul {d : ℕ} (c : ℝ) (x : Space (d + 1)) :
    horizontal (c • x) = c • horizontal x := by
  ext i
  rfl

private theorem norm_eq_sliceRadius {d : ℕ} (x : Space (d + 1)) :
    ‖x‖ = sliceRadius ‖(splitLast d x).1‖ (splitLast d x).2 := by
  rw [sliceRadius, ← splitLast_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem norm_horizontal_le {d : ℕ} (x : Space (d + 1)) : ‖horizontal x‖ ≤ ‖x‖ := by
  rw [norm_eq_sliceRadius x, splitLast_apply]
  exact left_le_sliceRadius (norm_nonneg _)

private theorem measurable_horizontal {d : ℕ} : Measurable (horizontal : Space (d + 1) → Space d) := by
  have h := measurable_fst.comp (splitLast d).measurable
  convert h using 1
  funext x
  simp only [Function.comp_apply, splitLast_apply]

private theorem measurable_last {d : ℕ} : Measurable (fun x : Space (d + 1) => x (Fin.last d)) := by
  have h := measurable_snd.comp (splitLast d).measurable
  convert h using 1
  funext x
  simp only [Function.comp_apply, splitLast_apply]

private theorem norm_splitLast_symm {d : ℕ} (z : Space d) (t : ℝ) :
    ‖(splitLast d).symm (z, t)‖ = sliceRadius ‖z‖ t := by
  rw [norm_eq_sliceRadius, MeasurableEquiv.apply_symm_apply]

private theorem dir_splitLast_symm {d : ℕ} (z : Space d) (t : ℝ) :
    let y := unitDirection ((splitLast d).symm (z, t))
    horizontal y = (sliceRadius ‖z‖ t)⁻¹ • z ∧
      y (Fin.last d) = t / sliceRadius ‖z‖ t := by
  let x := (splitLast d).symm (z, t)
  have he : (horizontal x, x (Fin.last d)) = (z, t) := by
    rw [← splitLast_apply]
    exact (splitLast d).apply_symm_apply _
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change horizontal (unitDirection x) = _ ∧ unitDirection x (Fin.last d) = _
  rw [unitDirection, horizontal_smul, norm_splitLast_symm]
  refine ⟨congrArg (fun z' => (sliceRadius ‖z‖ t)⁻¹ • z') h₁, ?_⟩
  change (sliceRadius ‖z‖ t)⁻¹ * x (Fin.last d) = _
  rw [show x (Fin.last d) = t from h₂, div_eq_inv_mul]

private def graphSign {d : ℕ} (h : Space d → ℝ) (r : ℝ) (y : Space (d + 1)) : ℝ :=
  signedBelow (h (r • horizontal y) / r) (y (Fin.last d))

private theorem measurable_graphSign {d : ℕ} {h : Space d → ℝ} (hh : Measurable h) (r : ℝ) :
    Measurable (graphSign h r) := by
  have hs : Measurable (fun x : Space (d + 1) => r • horizontal x) := by
    exact ((continuous_const_smul r).measurable :
      Measurable (fun z : Space d => r • z)).comp measurable_horizontal
  exact measurable_signedBelow ((hh.comp hs).div_const r) measurable_last

private theorem dir_graphSign {d : ℕ} {h : Space d → ℝ} {r : ℝ} (hr : 0 < r)
    {z : Space d} (hz : z ≠ 0) (t : ℝ) :
    graphSign h r (unitDirection ((splitLast d).symm (z, t))) = signedBelow (sliceThreshold h r z t) t := by
  have hN : 0 < sliceRadius ‖z‖ t := (norm_pos_iff.mpr hz).trans_le (left_le_sliceRadius (norm_nonneg _))
  have he := dir_splitLast_symm z t
  rw [graphSign, he.1, he.2, smul_smul, ← div_eq_mul_inv, signedBelow, signedBelow, sliceThreshold]
  congr 1
  rw [div_le_iff₀ hN, div_mul_eq_mul_div, mul_comm (h _), ← div_mul_eq_mul_div]

private theorem sphere_graph_tie_null {d : ℕ} (hd : 1 ≤ d) {h : Space d → ℝ} (hm : Measurable h)
    {K r : ℝ} (hK : 0 ≤ K) (hr : 0 < r) (hsmall : 2 * K * r < 1) (h0 : h 0 = 0)
    (hl : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → |h x - h y| ≤ K * r * ‖x - y‖) :
    ∀ᵐ u : sphere (0 : Space (d + 1)) 1 ∂(volume : Measure (Space (d + 1))).toSphere,
      (u : Space (d + 1)) (Fin.last d) ≠ h (r • horizontal u) / r := by
  let S : Set (Space (d + 1)) := {x | x (Fin.last d) = h (r • horizontal x) / r}
  have hs : Measurable (fun x : Space (d + 1) => r • horizontal x) := by
    exact ((continuous_const_smul r).measurable :
      Measurable (fun z : Space d => r • z)).comp measurable_horizontal
  have hS : MeasurableSet S := measurableSet_eq_fun measurable_last ((hm.comp hs).div_const r)
  let P : Set (Space d × ℝ) := (unitDirection ∘ (splitLast d).symm) ⁻¹' S
  have hP : MeasurableSet P := (measurable_unitDirection.comp (splitLast d).symm.measurable) hS
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hP0 : volume P = 0 := by
    change ((volume : Measure (Space d)).prod (volume : Measure ℝ)) P = 0
    rw [Measure.prod_apply hP]
    apply lintegral_eq_zero_of_ae_eq_zero
    have hzero : ∀ᵐ z : Space d ∂volume, z ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hzero] with z hz
    have hN (t : ℝ) : 0 < sliceRadius ‖z‖ t :=
      (norm_pos_iff.mpr hz).trans_le (left_le_sliceRadius (norm_nonneg _))
    have heq : (Prod.mk z ⁻¹' P) = {t : ℝ | t = sliceThreshold h r z t} := by
      ext t
      have he := dir_splitLast_symm z t
      change unitDirection ((splitLast d).symm (z, t)) (Fin.last d) =
        h (r • horizontal (unitDirection ((splitLast d).symm (z, t)))) / r ↔ _
      change _ ↔ t = sliceThreshold h r z t
      rw [he.1, he.2, smul_smul, ← div_eq_mul_inv, div_eq_iff (hN t).ne', sliceThreshold,
        div_mul_eq_mul_div, mul_comm (h _), ← div_mul_eq_mul_div]
    rw [heq]
    exact (slice_zero_unique hK hr hsmall h0 hl hz).countable.measure_zero _
  have hb : (volume : Measure (Space (d + 1))) (unitDirection ⁻¹' S) = 0 := by
    have hmp := (splitLast_preserves d).measure_preimage_emb (splitLast d).measurableEmbedding P
    rw [← hmp] at hP0
    simpa [P, preimage_preimage, Function.comp_def] using hP0
  change ∀ᵐ u : sphere (0 : Space (d + 1)) 1 ∂(volume : Measure (Space (d + 1))).toSphere,
    u ∉ Subtype.val ⁻¹' S
  rw [ae_iff]
  simp only [not_not]
  change (volume : Measure (Space (d + 1))).toSphere (Subtype.val ⁻¹' S) = 0
  rw [← Measure.map_apply measurable_subtype_coe hS, ← map_unitDirection,
    Measure.smul_apply, Measure.map_apply measurable_unitDirection hS,
    Measure.restrict_apply (measurable_unitDirection hS)]
  exact mul_eq_zero_of_right _ (measure_mono_null inter_subset_left hb)

private theorem normed_graph_excess {d : ℕ} (hd : 1 ≤ d) {E : Set (Space (d + 1))}
    (ch : InnerGraph E 0) {h : Space d → ℝ} (hm : Measurable h) {K r δ : ℝ}
    (hK : 0 ≤ K) (hr : 0 < r) (hrδ : r < δ) (hsmall : 2 * K * r < 1)
    (h0 : h 0 = 0) (hag : EqOn h ch.height (closedBall 0 r))
    (hl : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → |h x - h y| ≤ K * r * ‖x - y‖)
    (hg : ∀ x ∈ ball (0 : Space (d + 1)) δ,
      let y := ch.coordinates x
      (ch.height (horizontal y) < y (Fin.last d) → x ∈ E) ∧
        (x ∈ E → ch.height (horizontal y) ≤ y (Fin.last d))) :
    excess E r = (d + 1 : ℝ) * ∫ x in ball (0 : Space (d + 1)) 1,
      graphSign h r (unitDirection x) := by
  let e := ch.coordinates.symm
  have hrot := (sphereIsometry_preserves e).integral_comp
    (sphereIsometry e).measurableEmbedding (fun u : sphere (0 : Space (d + 1)) 1 =>
      Eᶜ.indicator (fun _ => (1 : ℝ)) (r • (u : Space (d + 1))) -
        E.indicator (fun _ => (1 : ℝ)) (r • (u : Space (d + 1))))
  have hball : (∫ u : sphere (0 : Space (d + 1)) 1, graphSign h r u
      ∂(volume : Measure (Space (d + 1))).toSphere) = (d + 1 : ℝ) *
      ∫ x in ball (0 : Space (d + 1)) 1, graphSign h r (unitDirection x) := by
    simpa [finrank_euclideanSpace] using integral_toSphere_eq_ball volume (measurable_graphSign hm r)
  rw [excess, ← hrot, ← hball]
  apply integral_congr_ae
  filter_upwards [sphere_graph_tie_null hd hm hK hr hsmall h0 hl] with u hu
  have hu1 := mem_sphere_zero_iff_norm.mp u.2
  have hx : r • e (u : Space (d + 1)) ∈ ball (0 : Space (d + 1)) δ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr, e.norm_map, hu1, mul_one]
    exact hrδ
  have hgr := hg _ hx
  dsimp only [e] at hgr
  simp only [map_smul, LinearIsometryEquiv.apply_symm_apply, horizontal_smul] at hgr
  have hmem : r • horizontal (u : Space (d + 1)) ∈ closedBall 0 r := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le ((norm_horizontal_le _).trans_eq hu1)
  have heq := hag hmem
  have h₁ := hgr.1
  have h₂ := hgr.2
  rw [← heq] at h₁ h₂
  change Eᶜ.indicator (fun _ => (1 : ℝ)) (r • e (u : Space (d + 1))) -
    E.indicator (fun _ => (1 : ℝ)) (r • e (u : Space (d + 1))) = graphSign h r u
  rw [graphSign, signedBelow]
  split
  · rename_i hv
    have hn : r • e (u : Space (d + 1)) ∉ E := by
      intro hmemE
      apply hu
      exact le_antisymm hv ((div_le_iff₀ hr).2 (by simpa [mul_comm] using h₂ hmemE))
    simp [hn]
  · rename_i hv
    have hmemE : r • e (u : Space (d + 1)) ∈ E := h₁
      (by simpa [mul_comm] using (div_lt_iff₀ hr).1 (lt_of_not_ge hv))
    simp [hmemE]

private def window (a : ℝ) : Set ℝ :=
  Ioo (-Real.sqrt (1 - a ^ 2)) (Real.sqrt (1 - a ^ 2))

private theorem in_split_ball {d : ℕ} (z : Space d) (t : ℝ) :
    (splitLast d).symm (z, t) ∈ ball (0 : Space (d + 1)) 1 ↔
      z ∈ ball (0 : Space d) 1 ∧ t ∈ window ‖z‖ := by
  rw [mem_ball_zero_iff, norm_splitLast_symm, mem_ball_zero_iff]
  constructor
  · intro ht
    have ha := (left_le_sliceRadius (t := t) (norm_nonneg z)).trans_lt ht
    refine ⟨ha, ?_⟩
    have hs := (sq_lt_sq₀ (Real.sqrt_nonneg _) zero_le_one).2 ht
    change sliceRadius ‖z‖ t ^ 2 < 1 ^ 2 at hs
    rw [sliceRadius_sq] at hs
    have hz : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [sq_nonneg t]
    have ht' : |t| < Real.sqrt (1 - ‖z‖ ^ 2) := by
      apply (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [sq_abs, Real.sq_sqrt hz]
      linarith
    exact abs_lt.mp ht'
  · rintro ⟨ha, ht⟩
    have hq : ‖z‖ ^ 2 < 1 ^ 2 := (sq_lt_sq₀ (norm_nonneg _) zero_le_one).2 ha
    have hz : 0 ≤ 1 - ‖z‖ ^ 2 := by linarith
    have hs := (sq_lt_sq₀ (abs_nonneg t) (Real.sqrt_nonneg _)).2 (abs_lt.mpr ht)
    rw [sq_abs, Real.sq_sqrt hz] at hs
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp
    change sliceRadius ‖z‖ t ^ 2 < 1 ^ 2
    rw [sliceRadius_sq]
    linarith

private theorem integral_ball_sections {d : ℕ} {F : Space (d + 1) → ℝ}
    (hF : IntegrableOn F (ball 0 1)) :
    let H := fun z : Space d => ∫ t in window ‖z‖, F ((splitLast d).symm (z, t))
    IntegrableOn H (ball 0 1) ∧
      (∫ x in ball (0 : Space (d + 1)) 1, F x) = ∫ z in ball (0 : Space d) 1, H z := by
  let S := ball (0 : Space (d + 1)) 1
  let B := ball (0 : Space d) 1
  let e := (splitLast d).symm
  let G : (Space d × ℝ) → ℝ := S.indicator F ∘ e
  let H := fun z : Space d => ∫ t in window ‖z‖, F (e (z, t))
  have hp := (splitLast_preserves d).symm (splitLast d)
  have hi : Integrable G ((volume : Measure (Space d)).prod volume) :=
    (hp.integrable_comp_emb e.measurableEmbedding).2 ((integrable_indicator_iff measurableSet_ball).2 hF)
  have he : (fun z => ∫ t, G (z, t)) = B.indicator H := by
    funext z
    change (∫ t, S.indicator F (e (z, t))) = B.indicator H z
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
      change (∫ t, S.indicator F (e (z, t))) = ∫ t in window ‖z‖, F (e (z, t))
      rw [← integral_indicator (show MeasurableSet (window ‖z‖) from measurableSet_Ioo)]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        change S.indicator F (e (z, t)) = (window ‖z‖).indicator (fun t => F (e (z, t))) t
        have ht : e (z, t) ∈ S ↔ t ∈ window ‖z‖ :=
          (in_split_ball z t).trans (and_iff_right hz)
        by_cases htw : t ∈ window ‖z‖
        · rw [indicator_of_mem htw, indicator_of_mem (ht.mpr htw)]
        · rw [indicator_of_notMem htw, indicator_of_notMem (fun h => htw (ht.mp h))]
    · rw [indicator_of_notMem hz]
      calc
        (∫ t, S.indicator F (e (z, t))) = ∫ _ : ℝ, (0 : ℝ) := by
          apply integral_congr_ae
          exact Eventually.of_forall fun t => indicator_of_notMem (fun ht => hz ((in_split_ball z t).mp ht).1) _
        _ = 0 := by simp
  change IntegrableOn H B ∧ _
  constructor
  · have hh := hi.integral_prod_left
    rw [he] at hh
    exact (integrable_indicator_iff measurableSet_ball).1 hh
  · rw [← integral_indicator measurableSet_ball, ← hp.integral_comp e.measurableEmbedding]
    change integral ((volume : Measure (Space d)).prod volume) G = ∫ z in B, H z
    rw [integral_prod _ hi, he, integral_indicator measurableSet_ball]

private theorem shell_volume {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : a ∈ Icc 0 1) :
    (volume : Measure (Space d)).real (ball 0 1 \ ball 0 a) ≤
      d * (1 - a) * (volume : Measure (Space d)).real (ball 0 1) := by
  let μ : Measure (Space d) := volume
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hdim : Module.finrank ℝ (Space d) = d := by simp [finrank_euclideanSpace]
  have hvol : μ.real (ball 0 a) = a ^ d * μ.real (ball 0 1) := by
    rw [measureReal_def, μ.addHaar_ball _ ha.1, hdim, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ha.1 _), measureReal_def]
  have hsub : μ.real (ball 0 1 \ ball 0 a) = μ.real (ball 0 1) - μ.real (ball 0 a) := by
    rw [measureReal_def, measure_sdiff (ball_subset_ball ha.2) measurableSet_ball.nullMeasurableSet
        measure_ball_lt_top.ne, ENNReal.toReal_sub_of_le (measure_mono (ball_subset_ball ha.2))
        measure_ball_lt_top.ne]
    rfl
  have hgeom (n : ℕ) : 1 - a ^ n ≤ n * (1 - a) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hpow := pow_le_one₀ ha.1 ha.2 (n := n)
      rw [pow_succ, Nat.cast_succ]
      nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr ha.2)]
  change μ.real (ball 0 1 \ ball 0 a) ≤ _
  rw [hsub, hvol]
  calc
    _ = (1 - a ^ d) * μ.real (ball 0 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hgeom d) ENNReal.toReal_nonneg

private theorem section_norm_error {d : ℕ} {h : Space d → ℝ} {K r : ℝ} (hK : 0 ≤ K)
    (hr : 0 < r) (hsmall : 2 * K * r < 1) (h0 : h 0 = 0)
    (hl : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → |h x - h y| ≤ K * r * ‖x - y‖)
    {z : Space d} (hz : z ≠ 0) (hzB : z ∈ ball (0 : Space d) 1) :
    |(∫ t in window ‖z‖, graphSign h r (unitDirection ((splitLast d).symm (z, t)))) -
      2 * (‖z‖ * h (r • unitDirection z) / r)| ≤
      16 * K ^ 3 * r ^ 3 +
        ((ball (0 : Space d) 1 \ ball 0 (1 - (2 * K * r) ^ 2)).indicator
          (fun _ => 4 * K * r)) z := by
  let a := ‖z‖
  let w := Real.sqrt (1 - a ^ 2)
  have ha : 0 < a := norm_pos_iff.mpr hz
  have ha1 : a < 1 := mem_ball_zero_iff.mp hzB
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  obtain ⟨b, hcross, hb, hbT⟩ := slice_crossing hK hr hsmall h0 hl hz
  have hg : (fun t => graphSign h r (unitDirection ((splitLast d).symm (z, t)))) = signedBelow b := by
    funext t
    rw [dir_graphSign hr hz, signedBelow, signedBelow]
    exact if_congr (hcross t) rfl rfl
  have hT0 : sliceThreshold h r z 0 = ‖z‖ * h (r • unitDirection z) / r := by
    rw [sliceThreshold, sliceRadius_zero (norm_nonneg _), unitDirection, smul_smul, ← div_eq_mul_inv]
    ring
  rw [hg, window, integral_signedBelow b _ hw, ← hT0]
  let q := max (-w) (min b w)
  have hq : |q - b| ≤ |b| := abs_clip_sub_le b w hw
  have hinner : z ∈ ball (0 : Space d) (1 - (2 * K * r) ^ 2) → q = b := by
    intro hzI
    have haI : a < 1 - (2 * K * r) ^ 2 := mem_ball_zero_iff.mp hzI
    have hw' : 2 * K * r * a ≤ w := by
      apply (sq_le_sq₀ (by positivity) hw).mp
      change (2 * K * r * a) ^ 2 ≤ (Real.sqrt (1 - a ^ 2)) ^ 2
      have ha2 : a ^ 2 ≤ a := by nlinarith
      rw [Real.sq_sqrt (by linarith)]
      have hx : (2 * K * r * a) ^ 2 ≤ (2 * K * r) ^ 2 := by
        exact (sq_le_sq₀ (by positivity) (by positivity)).2
          (mul_le_of_le_one_right (by positivity) ha1.le)
      linarith
    have hab : |b| ≤ w := hb.trans hw'
    dsimp [q]
    rw [min_eq_left (abs_le.mp hab).2, max_eq_right (abs_le.mp hab).1]
  have herr : |b - sliceThreshold h r z 0| ≤ 8 * K ^ 3 * r ^ 3 :=
    hbT.trans (mul_le_of_le_one_right (by positivity) ha1.le)
  change |2 * q - 2 * sliceThreshold h r z 0| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hbound := (abs_sub_le q b (sliceThreshold h r z 0)).trans (add_le_add_right herr _)
  by_cases hi : z ∈ ball (0 : Space d) (1 - (2 * K * r) ^ 2)
  · have hnot : z ∉ ball (0 : Space d) 1 \ ball 0 (1 - (2 * K * r) ^ 2) := fun h => h.2 hi
    rw [indicator_of_notMem hnot, hinner hi]
    linarith
  · rw [indicator_of_mem (show z ∈ ball (0 : Space d) 1 \ _ from ⟨hzB, hi⟩)]
    have hq' := hq.trans (hb.trans (mul_le_of_le_one_right (by positivity) ha1.le))
    linarith

private def radialMass (d : ℕ) : ℝ := ∫ z in ball (0 : Space d) 1, ‖z‖

private theorem radialMass_pos {d : ℕ} (hd : 1 ≤ d) : 0 < radialMass d := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hi : IntegrableOn (fun z : Space d => ‖z‖) (ball 0 1) volume :=
    Measure.integrableOn_of_bounded measure_ball_lt_top.ne continuous_norm.measurable.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_ball] with z hz; simpa using (mem_ball_zero_iff.mp hz).le)
  rw [radialMass, setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall norm_nonneg) hi]
  have he : Function.support (fun z : Space d => ‖z‖) ∩ ball 0 1 = ball 0 1 \ {0} := by
    ext x
    simp [Function.mem_support, and_comm]
  rw [he, measure_sdiff_null (measure_singleton (0 : Space d))]
  exact measure_ball_pos _ _ zero_lt_one

private theorem isometry_ball_integral {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d) (F : Space d → ℝ) :
    (∫ z in ball (0 : Space d) 1, F (e z)) = ∫ z in ball (0 : Space d) 1, F z := by
  let B := ball (0 : Space d) 1
  have hi : (fun z => B.indicator F (e z)) = B.indicator (fun z => F (e z)) := by
    funext z
    have hz : e z ∈ B ↔ z ∈ B := by simp [B, e.norm_map]
    by_cases h : z ∈ B
    · rw [indicator_of_mem h, indicator_of_mem (hz.mpr h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hz.mp h'))]
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  change integral volume (B.indicator (fun z => F (e z))) = integral volume (B.indicator F)
  rw [← hi]
  exact e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding (B.indicator F)

private theorem dir_isometry {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d) (z : Space d) :
    unitDirection (e z) = e (unitDirection z) := by simp [unitDirection, e.norm_map, e.map_smul]

private theorem norm_dir_le_one {d : ℕ} (z : Space d) : ‖unitDirection z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz, unitDirection]
  · rw [norm_unitDirection hz]

private theorem integrable_moment {d : ℕ} (i j : Fin d) :
    IntegrableOn (fun z : Space d => ‖z‖ * unitDirection z i * unitDirection z j) (ball 0 1) volume := by
  have hc (k : Fin d) : Measurable (fun z : Space d => unitDirection z k) := by
    refine (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin d => ℝ) k).continuous.measurable.comp
      measurable_unitDirection
  refine Measure.integrableOn_of_bounded measure_ball_lt_top.ne
    ((continuous_norm.measurable.mul (hc i)).mul (hc j)).aestronglyMeasurable (M := 1) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  have hz' : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  have hi := (PiLp.norm_apply_le (unitDirection z) i).trans (norm_dir_le_one z)
  have hj := (PiLp.norm_apply_le (unitDirection z) j).trans (norm_dir_le_one z)
  simpa only [norm_mul, norm_norm] using mul_le_one₀ (mul_le_one₀ hz' (norm_nonneg _) hi)
    (norm_nonneg _) hj

private theorem offdiag_moment {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    (∫ z in ball (0 : Space d) 1, ‖z‖ * unitDirection z i * unitDirection z j) = 0 := by
  let e : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.piLpCongrRight 2 fun k =>
    if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  have he (x : Space d) (k : Fin d) : (e x) k = if k = i then -x k else x k := by
    simp only [e, LinearIsometryEquiv.piLpCongrRight_apply, WithLp.ofLp_toLp]
    split <;> simp_all
  let f := fun z : Space d => ‖z‖ * unitDirection z i * unitDirection z j
  have hneg : (fun z => f (e z)) = fun z => -f z := by
    funext z
    simp [f, dir_isometry, e.norm_map, he, hij.symm]
  have h := isometry_ball_integral e f
  rw [hneg, integral_neg] at h
  linarith

private theorem eq_diag_moment {d : ℕ} (i j : Fin d) :
    (∫ z in ball (0 : Space d) 1, ‖z‖ * unitDirection z i * unitDirection z i) =
      ∫ z in ball (0 : Space d) 1, ‖z‖ * unitDirection z j * unitDirection z j := by
  let e : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have he (x : Space d) : (e x) j = x i := by
    change x ((Equiv.swap i j).symm j) = x i
    simp
  let f := fun z : Space d => ‖z‖ * unitDirection z j * unitDirection z j
  simpa only [f, e.norm_map, dir_isometry, he] using isometry_ball_integral e f

private theorem diag_moment {d : ℕ} (i : Fin d) :
    (∫ z in ball (0 : Space d) 1, ‖z‖ * unitDirection z i * unitDirection z i) = radialMass d / d := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  apply (eq_div_iff hd.ne').2
  have hone (z : Space d) : ∑ j : Fin d, ‖z‖ * unitDirection z j * unitDirection z j = ‖z‖ := by
    by_cases hz : z = 0
    · simp [hz]
    simp only [mul_assoc, ← pow_two, ← Finset.mul_sum]
    have h := EuclideanSpace.norm_sq_eq (unitDirection z)
    simp only [Real.norm_eq_abs, sq_abs, norm_unitDirection hz, one_pow] at h
    rw [← h, mul_one]
  have hs : radialMass d = ∑ j : Fin d,
      ∫ z in ball (0 : Space d) 1, ‖z‖ * unitDirection z j * unitDirection z j := by
    rw [radialMass, ← integral_finsetSum _ (fun j _ => integrable_moment j j)]
    exact integral_congr_ae (Eventually.of_forall fun z => (hone z).symm)
  rw [hs]
  simp only [eq_diag_moment _ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem integral_hessian {d : ℕ} (A : Space d [×2]→L[ℝ] ℝ) :
    (∫ z in ball (0 : Space d) 1, ‖z‖ * A (fun _ => unitDirection z)) =
      (radialMass d / d) * ∑ i : Fin d, A (fun _ => EuclideanSpace.single i 1) := by
  let b (i : Fin d) := EuclideanSpace.single i (1 : ℝ)
  let B : Space d →L[ℝ] Space d →L[ℝ] ℝ :=
    (continuousMultilinearCurryFin1 ℝ (Space d) ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp A.curryLeft
  have hB (x : Space d) : B x x = A (fun _ => x) := by
    simp only [B, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, continuousMultilinearCurryFin1_apply,
      ContinuousMultilinearMap.curryLeft_apply]
    congr 1
    funext k
    fin_cases k <;> rfl
  have hrepr (x : Space d) : ∑ i : Fin d, x i • b i = x := by
    have h := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.sum_repr x
    change ∑ i, (EuclideanSpace.basisFun (Fin d) ℝ).repr x i •
      (EuclideanSpace.basisFun (Fin d) ℝ) i = x at h
    simpa only [b, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using h
  have hexpand (x : Space d) : A (fun _ => x) = ∑ i : Fin d, ∑ j : Fin d, x i * x j * B (b i) (b j) := by
    rw [← hB x]
    conv_lhs => rw [← hrepr x]
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have he (z : Space d) : ‖z‖ * A (fun _ => unitDirection z) =
      ∑ i : Fin d, ∑ j : Fin d, (‖z‖ * unitDirection z i * unitDirection z j) * B (b i) (b j) := by
    rw [hexpand]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  have hi (i j : Fin d) : IntegrableOn
      (fun z : Space d => (‖z‖ * unitDirection z i * unitDirection z j) * B (b i) (b j))
      (ball 0 1) volume := (integrable_moment i j).mul_const _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), integral_mul_const]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [diag_moment i, hB]
  · intro j _ hji
    rw [offdiag_moment i j hji.symm, zero_mul]
  · simp

private def graphProfile {d : ℕ} (h : Space d → ℝ) (r : ℝ) : ℝ :=
  (∫ z in ball (0 : Space d) 1, ‖z‖ * h (r • unitDirection z)) / r

private theorem profile_integrable {d : ℕ} {h : Space d → ℝ} (hh : Measurable h)
    {r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M) (hb : ∀ x, ‖x‖ ≤ r → |h x| ≤ M) :
    IntegrableOn (fun z : Space d => ‖z‖ * h (r • unitDirection z)) (ball 0 1) := by
  have hm := hh.comp ((continuous_const_smul r).measurable.comp
    (measurable_unitDirection : Measurable (unitDirection : Space d → Space d)))
  refine Measure.integrableOn_of_bounded measure_ball_lt_top.ne
    (continuous_norm.measurable.mul hm).aestronglyMeasurable (M := M) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  have hdir : ‖r • unitDirection z‖ ≤ r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
    exact mul_le_of_le_one_right hr (norm_dir_le_one z)
  rw [norm_mul, norm_norm, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hb _ hdir) (norm_nonneg _)).trans
    (mul_le_of_le_one_left hM (mem_ball_zero_iff.mp hz).le)

private theorem local_graph_profile {d : ℕ} (hd : 1 ≤ d) {E : Set (Space (d + 1))}
    (ch : InnerGraph E 0) : ∃ C ≥ 0, ∃ ε > 0, ∀ r ∈ Ioo 0 ε,
      |excess E r - 2 * (d + 1 : ℝ) * graphProfile ch.height r| ≤ C * r ^ 3 := by
  classical
  obtain ⟨δ, hδ, hh, hg⟩ := ch.local_graph
  simp only [sub_zero] at hg
  obtain ⟨K, hK, η, hη, hl⟩ := height_lipschitz hδ hh ch.tangent_horizontal
  let h := (ball (0 : Space d) δ).piecewise ch.height (fun _ => 0)
  have hm : Measurable h :=
    hh.continuousOn.measurable_piecewise continuousOn_const measurableSet_ball
  have h0 : h 0 = 0 := (piecewise_eq_of_mem _ _ _ (mem_ball_self hδ)).trans ch.height_zero
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let C := (d + 1 : ℝ) * (16 * K ^ 3 * V + 16 * K ^ 3 * d * V)
  refine ⟨C, by dsimp [C, V]; positivity, min η (1 / (2 * K)), ?_, ?_⟩
  · exact lt_min hη.1 (by positivity)
  intro r hr
  have hr0 : 0 < r := hr.1
  have hrη := hr.2.trans_le (min_le_left _ _)
  have hrδ := hrη.trans hη.2
  have hs : 2 * K * r < 1 := by
    have hr' := hr.2.trans_le (min_le_right η (1 / (2 * K)))
    have hh' := (lt_div_iff₀ (show 0 < 2 * K by positivity)).1 hr'
    linarith
  have hag : EqOn h ch.height (closedBall 0 r) := fun z hz =>
    piecewise_eq_of_mem _ _ _ (closedBall_subset_ball hrδ hz)
  have hLip : ∀ x y : Space d, ‖x‖ ≤ r → ‖y‖ ≤ r → |h x - h y| ≤ K * r * ‖x - y‖ := by
    intro x y hx hy
    rw [hag (mem_closedBall_zero_iff.mpr hx), hag (mem_closedBall_zero_iff.mpr hy)]
    exact hl r ⟨hr0, hrη⟩ x y hx hy
  rw [normed_graph_excess hd ch hm hK.le hr0 hrδ hs h0 hag hLip hg]
  let F : Space (d + 1) → ℝ := graphSign h r ∘ unitDirection
  have hF : IntegrableOn F (ball 0 1) := by
    refine Measure.integrableOn_of_bounded measure_ball_lt_top.ne
      ((measurable_graphSign hm r).comp measurable_unitDirection).aestronglyMeasurable (M := 1) ?_
    exact Eventually.of_forall fun x => by
      change ‖graphSign h r (unitDirection x)‖ ≤ 1
      unfold graphSign signedBelow
      split <;> simp
  obtain ⟨hHi, hsections⟩ := integral_ball_sections hF
  rw [show (fun x => graphSign h r (unitDirection x)) = F from rfl, hsections]
  let H := fun z : Space d => ∫ t in window ‖z‖, F ((splitLast d).symm (z, t))
  let J := fun z : Space d => ‖z‖ * h (r • unitDirection z)
  have hJ : IntegrableOn J (ball 0 1) :=
    profile_integrable hm hr0.le (by positivity : 0 ≤ K * r * r) (fun x hx => by
      have hLx := hLip x 0 hx (by simpa using hr0.le)
      simp only [h0, sub_zero] at hLx
      exact hLx.trans (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ K * r)))
  have heq : graphProfile ch.height r = (∫ z in ball (0 : Space d) 1, J z) / r := by
    unfold graphProfile
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      have hz : r • unitDirection z ∈ closedBall (0 : Space d) r := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
        exact mul_le_of_le_one_right hr0.le (norm_dir_le_one _)
      dsimp [J]
      rw [hag hz]
  let B := ball (0 : Space d) 1
  let S := B \ ball 0 (1 - (2 * K * r) ^ 2)
  let G := fun z : Space d => 2 * (J z / r)
  have hGi : IntegrableOn G B := (hJ.div_const r).const_mul 2
  have hS : MeasurableSet S := measurableSet_ball.diff measurableSet_ball
  let μ := (volume : Measure (Space d)).restrict B
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  let Q := fun z : Space d => 16 * K ^ 3 * r ^ 3 + S.indicator (fun _ => 4 * K * r) z
  have hQi : Integrable Q μ := (integrable_const _).add ((integrable_const _).indicator hS)
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hz0 : ∀ᵐ z : Space d ∂μ, z ≠ 0 := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  have hb : (fun z => |H z - G z|) ≤ᵐ[μ] Q := by
    filter_upwards [hz0, ae_restrict_mem measurableSet_ball] with z hz hzB
    exact section_norm_error hK.le hr0 hs h0 hLip hz hzB
  have hV : (∫ z, Q z ∂μ) ≤
      (16 * K ^ 3 * V + 16 * K ^ 3 * d * V) * r ^ 3 := by
    have hSvolume := shell_volume hd (a := 1 - (2 * K * r) ^ 2)
      ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hs.le) (by positivity : 0 ≤ 2 * K * r)],
        by nlinarith [sq_nonneg (2 * K * r)]⟩
    have hμS : μ.real S = (volume : Measure (Space d)).real S := by
      rw [show μ = (volume : Measure (Space d)).restrict B from rfl, measureReal_restrict_apply hS,
        inter_eq_left.mpr diff_subset]
    change (∫ z, (16 * K ^ 3 * r ^ 3 : ℝ) + S.indicator (fun _ => 4 * K * r) z ∂μ) ≤ _
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hS), integral_const,
      integral_indicator_const _ hS, hμS, show μ.real univ = V from measureReal_restrict_apply_univ _]
    simp only [smul_eq_mul]
    calc
      _ ≤ V * (16 * K ^ 3 * r ^ 3) + (d * (1 - (1 - (2 * K * r) ^ 2)) * V) * (4 * K * r) := by
        exact add_le_add_right (mul_le_mul_of_nonneg_right hSvolume (show 0 ≤ 4 * K * r by positivity)) _
      _ = _ := by ring
  have hInt : |(∫ z, H z ∂μ) - ∫ z, G z ∂μ| ≤
      (16 * K ^ 3 * V + 16 * K ^ 3 * d * V) * r ^ 3 := by
    rw [← integral_sub hHi hGi]
    exact abs_integral_le_integral_abs.trans ((integral_mono_ae (hHi.sub hGi).abs hQi hb).trans hV)
  have heG : (∫ z, G z ∂μ) = 2 * graphProfile ch.height r := by
    simp only [G, integral_const_mul, integral_div, heq]
    rfl
  rw [heG] at hInt
  change |(d + 1 : ℝ) * (∫ z, H z ∂μ) - 2 * (d + 1) * graphProfile ch.height r| ≤ _
  rw [show 2 * (d + 1 : ℝ) * graphProfile ch.height r =
    (d + 1) * (2 * graphProfile ch.height r) by ring, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  dsimp [C]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hInt (by positivity)

private theorem profile_taylor {d : ℕ} {E : Set (Space (d + 1))} (ch : InnerGraph E 0) :
    ∃ C ≥ 0, ∃ ε > 0, ∀ r ∈ Ioo 0 ε,
      |2 * graphProfile ch.height r - (radialMass d / d) * meanCurvature ch * r| ≤ C * r ^ 3 := by
  classical
  obtain ⟨δ, hδ, hh, _⟩ := ch.local_graph
  obtain ⟨C, hC, ε, hε, hT⟩ := even_height_taylor hδ hh ch.height_zero ch.tangent_horizontal
  obtain ⟨K, hK, η, hη, hL⟩ := height_lipschitz hδ hh ch.tangent_horizontal
  let V := (volume : Measure (Space d)).real (ball 0 1)
  refine ⟨C * V, mul_nonneg hC ENNReal.toReal_nonneg, min ε η, lt_min hε hη.1, ?_⟩
  intro r hr
  have hr0 : 0 < r := hr.1
  have hrε := hr.2.trans_le (min_le_left _ _)
  have hrη := hr.2.trans_le (min_le_right _ _)
  have hrδ := hrη.trans hη.2
  let h := (ball (0 : Space d) δ).piecewise ch.height (fun _ => 0)
  have hm : Measurable h :=
    hh.continuousOn.measurable_piecewise continuousOn_const measurableSet_ball
  have hagr (x : Space d) (hx : ‖x‖ ≤ r) : h x = ch.height x :=
    piecewise_eq_of_mem _ _ _ (mem_ball_zero_iff.mpr (hx.trans_lt hrδ))
  have hd (z : Space d) : ‖r • unitDirection z‖ ≤ r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    exact mul_le_of_le_one_right hr0.le (norm_dir_le_one _)
  let B := ball (0 : Space d) 1
  let μ := (volume : Measure (Space d)).restrict B
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  let J := fun z : Space d => ‖z‖ * ch.height (r • unitDirection z)
  have hJ : Integrable J μ := by
    have hJe : J = fun z : Space d => ‖z‖ * h (r • unitDirection z) := by
      funext z
      exact congrArg (fun a : ℝ => ‖z‖ * a) (hagr _ (hd z)).symm
    rw [hJe]
    exact profile_integrable hm hr0.le (by positivity : 0 ≤ K * r * r) (fun x hx => by
      rw [hagr x hx]
      have hLx := hL r ⟨hr0, hrη⟩ x 0 hx (by simpa using hr0.le)
      rw [ch.height_zero, sub_zero, sub_zero] at hLx
      exact hLx.trans (mul_le_mul_of_nonneg_left hx (by positivity)))
  let N := fun z : Space d => ‖z‖ * ch.height (-(r • unitDirection z))
  let e : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.neg ℝ
  have he : (fun z => J (e z)) = N := by
    funext z
    dsimp only [J, N]
    rw [e.norm_map, dir_isometry]
    simp [e, smul_neg]
  have hNi : Integrable N μ := by
    have hJ' : Integrable (B.indicator J) volume := (integrable_indicator_iff measurableSet_ball).2 hJ
    have h := (e.measurePreserving.integrable_comp_emb e.toHomeomorph.measurableEmbedding).2 hJ'
    have hb : (fun z => B.indicator J (e z)) = B.indicator N := by
      funext z
      have hz : e z ∈ B ↔ z ∈ B := by simp [B, e.norm_map]
      by_cases hmem : z ∈ B
      · rw [indicator_of_mem (hz.mpr hmem), indicator_of_mem hmem, ← he]
      · rw [indicator_of_notMem (fun h' => hmem (hz.mp h')), indicator_of_notMem hmem]
    change Integrable (fun z => B.indicator J (e z)) volume at h
    rw [hb] at h
    exact (integrable_indicator_iff measurableSet_ball).1 h
  have hN : (∫ z, N z ∂μ) = ∫ z, J z ∂μ := by
    rw [← he]
    exact isometry_ball_integral e J
  let A := iteratedFDeriv ℝ 2 ch.height 0
  let P := fun z : Space d => ‖z‖ * A (fun _ => unitDirection z)
  have hP : Integrable P μ := by
    have hmA : Measurable (fun x : Space d => A (fun _ => x)) :=
      ((show Continuous (fun v => A v) from A.cont).comp (continuous_pi fun _ => continuous_id)).measurable
    have h := profile_integrable hmA zero_le_one (norm_nonneg A) (fun x hx => by
      have hA := A.le_opNorm (fun _ => x)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.norm_eq_abs] at hA
      exact hA.trans (mul_le_of_le_one_right (norm_nonneg A) (pow_le_one₀ (norm_nonneg _) hx)))
    simpa only [one_smul, P, μ, B, IntegrableOn] using h
  have hPh : (∫ z, P z ∂μ) = (radialMass d / d) * meanCurvature ch :=
    integral_hessian A
  have hAE : ∀ᵐ z : Space d ∂μ, |J z + N z - r ^ 2 * P z| ≤ C * r ^ 4 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hJz := hT (r • unitDirection z) ((hd z).trans_lt hrε)
    have hA : A (fun _ => r • unitDirection z) = r ^ 2 * A (fun _ => unitDirection z) := by
      simpa [smul_eq_mul, Fintype.card_fin] using
        A.map_smul_univ (fun _ => r) (fun _ => unitDirection z)
    rw [hA] at hJz
    have hzN : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
    have heq : J z + N z - r ^ 2 * P z =
        ‖z‖ * (ch.height (r • unitDirection z) + ch.height (-(r • unitDirection z)) -
          r ^ 2 * A (fun _ => unitDirection z)) := by dsimp [J, N, P]; ring
    rw [heq, abs_mul, abs_of_nonneg (norm_nonneg _)]
    calc
      _ ≤ |ch.height (r • unitDirection z) + ch.height (-(r • unitDirection z)) -
          r ^ 2 * A (fun _ => unitDirection z)| := mul_le_of_le_one_left (abs_nonneg _) hzN
      _ ≤ C * r ^ 4 := hJz.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hd z) _) hC)
  have hInt : |(∫ z, J z ∂μ) + (∫ z, N z ∂μ) - r ^ 2 * (∫ z, P z ∂μ)| ≤ V * (C * r ^ 4) := by
    rw [← integral_add hJ hNi, ← integral_const_mul]
    have hcombine := integral_sub (hJ.add hNi) (hP.const_mul (r ^ 2))
    change (∫ z, J z + N z - r ^ 2 * P z ∂μ) =
      (∫ z, J z + N z ∂μ) - (∫ z, r ^ 2 * P z ∂μ) at hcombine
    rw [← hcombine]
    refine abs_integral_le_integral_abs.trans (le_trans
      (integral_mono_ae ((hJ.add hNi).sub (hP.const_mul _)).abs (integrable_const _) hAE) ?_)
    rw [integral_const, show μ.real univ = V from measureReal_restrict_apply_univ _]
    rfl
  rw [hN, hPh] at hInt
  have hEq : r * (2 * graphProfile ch.height r - (radialMass d / d) * meanCurvature ch * r) =
      (∫ z, J z ∂μ) + (∫ z, J z ∂μ) - r ^ 2 * ((radialMass d / d) * meanCurvature ch) := by
    change r * (2 * ((∫ z, J z ∂μ) / r) - _) = _
    field_simp
    ring
  rw [← hEq, abs_mul, abs_of_pos hr0] at hInt
  apply (mul_le_mul_iff_of_pos_left hr0).mp
  calc
    _ ≤ V * (C * r ^ 4) := hInt
    _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_449685.main := by
  intro d hd
  let c := (d + 1 : ℝ) * (radialMass d / d)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨c, mul_pos (by positivity) (div_pos (radialMass_pos hd) hd0), ?_⟩
  intro E _ _ ch
  obtain ⟨C, hC, ε, hε, hG⟩ := local_graph_profile hd ch
  obtain ⟨M, hM, η, hη, hT⟩ := profile_taylor ch
  have hO : (fun r : ℝ => excess E r - c * meanCurvature ch * r)
      =O[𝓝[Set.Ioi 0] (0 : ℝ)] (fun r : ℝ => r ^ 3) := by
    refine Asymptotics.isBigO_iff.2 ⟨C + (d + 1 : ℝ) * M, ?_⟩
    apply eventually_nhdsWithin_iff.2
    filter_upwards [gt_mem_nhds (lt_min hε hη)] with r hsmall hr
    have hr0 : 0 < r := hr
    have hg := hG r ⟨hr0, hsmall.trans_le (min_le_left _ _)⟩
    have ht := hT r ⟨hr0, hsmall.trans_le (min_le_right _ _)⟩
    have he : excess E r - c * meanCurvature ch * r =
        (excess E r - 2 * (d + 1 : ℝ) * graphProfile ch.height r) +
          (d + 1 : ℝ) *
            (2 * graphProfile ch.height r - (radialMass d / d) * meanCurvature ch * r) := by
      dsimp [c]
      ring
    change |excess E r - c * meanCurvature ch * r| ≤ (C + (d + 1 : ℝ) * M) * |r ^ 3|
    rw [abs_of_nonneg (pow_nonneg hr0.le 3), he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (d + 1 : ℝ) by positivity)]
    calc
      _ ≤ C * r ^ 3 + (d + 1 : ℝ) * (M * r ^ 3) :=
        add_le_add hg (mul_le_mul_of_nonneg_left ht (by positivity))
      _ = _ := by ring
  exact hO.trans_isLittleO ((Asymptotics.isLittleO_pow_pow (m := 2) (n := 3) (by omega)).mono nhdsWithin_le_nhds)
