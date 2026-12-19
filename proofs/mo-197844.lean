import OMAStatements.S_mo_197844

/- The crux is the distributional curl obstruction on the unit square R = (0,1)².
For every v : Euclidean 2 → ℝ and g : Euclidean 2 → Euclidean 2 with
MemLp g 2 (volume.restrict (halfSpace 1)), HasWeakGradient v g, and
∀ z ∈ R, v z = z 1, and for every smooth compactly supported real ψ on
Euclidean 2 with tsupport ψ ⊆ halfSpace 1, one has
∫ z in halfSpace 1 \ R, (g z 1 * ∂₀ψ z - g z 0 * ∂₁ψ z) =
  -(∫ z in R, ∂₀ψ z).
The mixed derivatives of ψ commute, and g = (0,1) almost everywhere on R.
-/

namespace OMA
open S_mo_197844 MeasureTheory Set Filter Function
open scoped ENNReal InnerProductSpace Topology

noncomputable section

private abbrev smoothOrder : WithTop ℕ∞ := (⊤ : ℕ∞)
private abbrev Plane := Euclidean (1 + 1)
private def X : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0
private def Y : Plane →L[ℝ] ℝ := EuclideanSpace.proj 1
private def baseX : Euclidean 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
private def unit (i : Fin 2) : Plane := EuclideanSpace.single i 1
private def pt (s t : ℝ) : Plane := WithLp.toLp 2 ![s, t]
private def baseInterval : Set (Euclidean 1) := baseX ⁻¹' Ioo 0 1
private def roof : baseInterval → ℝ := fun _ => 1
private def square : Set Plane := X ⁻¹' Ioo 0 1 ∩ Y ⁻¹' Ioo 0 1
private def region : Set Plane := graphRegion baseInterval roof

private lemma X_pt (s t : ℝ) : X (pt s t) = s := rfl
private lemma Y_pt (s t : ℝ) : Y (pt s t) = t := rfl
private lemma X_unit_zero : X (unit 0) = 1 := by simp [X, unit]
private lemma Y_unit_zero : Y (unit 0) = 0 := by simp [Y, unit]
private lemma Y_unit_one : Y (unit 1) = 1 := by simp [Y, unit]
private lemma inner_unit (z : Plane) (i : Fin 2) : ⟪z, unit i⟫_ℝ = z i := by
  simp [unit, EuclideanSpace.inner_single_right]
private lemma height_eq (z : Plane) : height (d := 1) z = Y z := rfl
private lemma halfSpace_open : IsOpen (halfSpace 1) :=
  isOpen_lt continuous_const Y.continuous
private lemma square_open : IsOpen square :=
  (isOpen_Ioo.preimage X.continuous).inter (isOpen_Ioo.preimage Y.continuous)

private lemma mem_region (z : Plane) :
    z ∈ region ↔ X z ∈ Ioo 0 1 ∧ Y z ∈ Ico 0 1 := by
  change (∃ hx : X z ∈ Ioo 0 1, Y z ∈ Ico 0 1) ↔ _
  exact exists_prop

private lemma square_half_region : square = halfSpace 1 ∩ region := by
  ext z
  rw [mem_inter_iff, mem_region]
  change (X z ∈ Ioo 0 1 ∧ 0 < Y z ∧ Y z < 1) ↔
    (0 < Y z ∧ X z ∈ Ioo 0 1 ∧ 0 ≤ Y z ∧ Y z < 1)
  constructor
  · rintro ⟨hx, hy, hy'⟩
    exact ⟨hy, hx, hy.le, hy'⟩
  · rintro ⟨hy, hx, _, hy'⟩
    exact ⟨hx, hy, hy'⟩

private lemma square_subset_half : square ⊆ halfSpace 1 := by
  rw [square_half_region]
  exact inter_subset_left

private lemma square_subset_region : square ⊆ region := by
  rw [square_half_region]
  exact inter_subset_right

private lemma plane_norm_sq (z : Plane) : ‖z‖ ^ 2 = (X z) ^ 2 + (Y z) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private lemma region_bounded : Bornology.IsBounded region := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mpr ⟨2, ?_⟩
  intro z hz
  obtain ⟨⟨hx, hx'⟩, hy, hy'⟩ := (mem_region z).mp hz
  change 0 < X z at hx
  change X z < 1 at hx'
  change 0 ≤ Y z at hy
  change Y z < 1 at hy'
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [plane_norm_sq z, norm_nonneg z, mul_nonneg hx.le (sub_nonneg.mpr hx'.le),
    mul_nonneg hy (sub_nonneg.mpr hy'.le)]

private lemma base_nonempty : baseInterval.Nonempty := by
  refine ⟨EuclideanSpace.single 0 (1 / 2), ?_⟩
  change (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)) 0 ∈ Ioo 0 1
  norm_num

private lemma base_open : IsOpen baseInterval := isOpen_Ioo.preimage baseX.continuous

private lemma base_convex : Convex ℝ baseInterval :=
  (convex_Ioo (0 : ℝ) 1).linear_preimage baseX.toLinearMap

private lemma base_bounded : Bornology.IsBounded baseInterval := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : Euclidean 1)).mpr ⟨1, ?_⟩
  intro z hz
  change baseX z ∈ Ioo 0 1 at hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖z‖ ^ 2 = (baseX z) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    rfl
  nlinarith [norm_nonneg z, hz.1, hz.2,
    mul_nonneg hz.1.le (sub_nonneg.mpr hz.2.le)]

private def direction (i : Fin 2) (f : Plane → ℝ) (z : Plane) : ℝ :=
  fderiv ℝ f z (unit i)

private abbrev dx := direction 0
private abbrev dy := direction 1

private lemma direction_smooth {f : Plane → ℝ} (hf : ContDiff ℝ smoothOrder f) (i : Fin 2) :
    ContDiff ℝ smoothOrder (direction i f) :=
  (hf.fderiv_right (show smoothOrder + 1 ≤ smoothOrder by simp [smoothOrder])).clm_apply
    contDiff_const

private lemma direction_test {f : Plane → ℝ} (hf : IsTestFunction f) (i : Fin 2) :
    IsTestFunction (direction i f) :=
  ⟨direction_smooth hf.1 i, hf.2.1.fderiv_apply (𝕜 := ℝ) (unit i),
    (tsupport_fderiv_apply_subset ℝ (unit i)).trans hf.2.2⟩

private lemma direction_commute {f : Plane → ℝ} (hf : ContDiff ℝ smoothOrder f) :
    direction 1 (dx f) = direction 0 (dy f) := by
  funext z
  have htwo : (2 : WithTop ℕ∞) ≤ smoothOrder :=
    WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by rwa [one_add_one_eq_two])).differentiable one_ne_zero z
  have hs : IsSymmSndFDerivAt ℝ f z :=
    hf.contDiffAt.isSymmSndFDerivAt (by simpa using htwo)
  have hd (i : Fin 2) : fderiv ℝ (direction i f) z =
      (fderiv ℝ (fderiv ℝ f) z).flip (unit i) := by
    change fderiv ℝ (fun x => fderiv ℝ f x (unit i)) z = _
    rw [fderiv_clm_apply hf' (differentiableAt_const (unit i))]
    simp
  change fderiv ℝ (direction 0 f) z (unit 1) = fderiv ℝ (direction 1 f) z (unit 0)
  rw [hd, hd, ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
  exact hs.eq (unit 1) (unit 0)

private lemma coordinate_memLp {g : Plane → Plane} {μ : Measure Plane}
    (hg : MemLp g 2 μ) (i : Fin 2) : MemLp (fun z => g z i) 2 μ := by
  simpa only [inner_unit] using hg.inner_const (𝕜 := ℝ) (unit i)

private lemma integral_mul_on {s : Set Plane} {f ψ : Plane → ℝ}
    (hψ : tsupport ψ ⊆ s) : (∫ z in s, f z * ψ z) = ∫ z, f z * ψ z := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hψ h)), mul_zero]

private lemma gradient_coordinate_on_square (v : Plane → ℝ) (g : Plane → Plane)
    (hg : MemLp g 2 (volume.restrict (halfSpace 1)))
    (hw : HasWeakGradient v g) (hv : ∀ z ∈ square, v z = Y z) (i : Fin 2) :
    ∀ᵐ z ∂volume.restrict square, g z i = Y (unit i) := by
  have hgi := coordinate_memLp hg i
  have hgR := hgi.mono_measure (Measure.restrict_mono_set volume square_subset_half)
  have ha := square_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (f := fun z => g z i - Y (unit i)) (μ := volume)
    (locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hgR.locallyIntegrable (by norm_num)).sub (locallyIntegrable_const _))) ?_
  · exact (ae_restrict_iff' square_open.measurableSet).2
      (ha.mono fun z hz hR => sub_eq_zero.mp (hz hR))
  · intro φ hφ hφc hφR
    have hdφ : Continuous (direction i φ) := (direction_smooth hφ i).continuous
    have hdφc : HasCompactSupport (direction i φ) := hφc.fderiv_apply (𝕜 := ℝ) (unit i)
    have hdφR : tsupport (direction i φ) ⊆ square :=
      (tsupport_fderiv_apply_subset ℝ (unit i)).trans hφR
    have hφH := hφR.trans square_subset_half
    have hw' := hw φ (unit i) ⟨hφ, hφc, hφH⟩
    simp only [inner_unit] at hw'
    change (∫ z in halfSpace 1, v z * direction i φ z) =
        -(∫ z in halfSpace 1, g z i * φ z) at hw'
    have hleft : (∫ z in halfSpace 1, v z * direction i φ z) =
        ∫ z, Y z * direction i φ z := by
      rw [integral_mul_on (hdφR.trans square_subset_half), ← integral_mul_on hdφR,
        ← integral_mul_on (f := Y) hdφR]
      exact setIntegral_congr_fun square_open.measurableSet (fun z hz => by rw [hv z hz])
    have hip : (∫ z, Y z * direction i φ z) = -(∫ z, Y (unit i) * φ z) := by
      have hY : ∀ z : Plane, fderiv ℝ (Y : Plane → ℝ) z = Y := fun z => Y.fderiv
      have hp : Integrable (fun z => Y (unit i) * φ z) volume :=
        (continuous_const.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
      simpa only [direction, hY] using
        (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
          (f := (Y : Plane → ℝ)) (g := φ) (v := unit i)
          (by simpa only [hY] using hp)
          ((Y.continuous.mul hdφ).integrable_of_hasCompactSupport hdφc.mul_left)
          ((Y.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
          (fun _ _ => Y.differentiableAt) (fun z _ => hφ.differentiable (by simp) z))
    rw [hleft, hip, neg_inj, ← integral_mul_on (s := halfSpace 1) (f := fun _ => Y (unit i)) hφH]
      at hw'
    change (∫ z, φ z * (g z i - Y (unit i))) = 0
    simp_rw [mul_comm (φ _)]
    rw [← integral_mul_on (s := halfSpace 1) (f := fun z => g z i - Y (unit i)) hφH]
    simp only [sub_mul]
    have hφlp : MemLp φ 2 (volume.restrict (halfSpace 1)) :=
      hφ.continuous.memLp_of_hasCompactSupport hφc
    have hgφ : Integrable (fun z => g z i * φ z) (volume.restrict (halfSpace 1)) :=
      hgi.integrable_mul hφlp
    have hYφ : Integrable (fun z => Y (unit i) * φ z) (volume.restrict (halfSpace 1)) :=
      (continuous_const.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
    rw [integral_sub hgφ hYφ, ← hw', sub_self]

private lemma curl_obstruction (v : Plane → ℝ) (g : Plane → Plane)
    (hg : MemLp g 2 (volume.restrict (halfSpace 1)))
    (hw : HasWeakGradient v g) (hv : ∀ z ∈ square, v z = Y z)
    (ψ : Plane → ℝ) (hψ : IsTestFunction ψ) :
    (∫ z in halfSpace 1 \ square, g z 1 * dx ψ z - g z 0 * dy ψ z) =
      -(∫ z in square, dx ψ z) := by
  have hx := direction_test hψ 0
  have hy := direction_test hψ 1
  have hxlp : MemLp (dx ψ) 2 (volume.restrict (halfSpace 1)) :=
    hx.1.continuous.memLp_of_hasCompactSupport hx.2.1
  have hylp : MemLp (dy ψ) 2 (volume.restrict (halfSpace 1)) :=
    hy.1.continuous.memLp_of_hasCompactSupport hy.2.1
  have hintx : Integrable (fun z => g z 1 * dx ψ z) (volume.restrict (halfSpace 1)) :=
    (coordinate_memLp hg 1).integrable_mul hxlp
  have hinty : Integrable (fun z => g z 0 * dy ψ z) (volume.restrict (halfSpace 1)) :=
    (coordinate_memLp hg 0).integrable_mul hylp
  have hint : IntegrableOn (fun z => g z 1 * dx ψ z - g z 0 * dy ψ z) (halfSpace 1) :=
    hintx.sub hinty
  have hwhole : (∫ z in halfSpace 1, g z 1 * dx ψ z - g z 0 * dy ψ z) = 0 := by
    have hwx := hw (dx ψ) (unit 1) hx
    have hwy := hw (dy ψ) (unit 0) hy
    simp only [inner_unit] at hwx hwy
    change (∫ z in halfSpace 1, v z * direction 1 (dx ψ) z) =
      -(∫ z in halfSpace 1, g z 1 * dx ψ z) at hwx
    change (∫ z in halfSpace 1, v z * direction 0 (dy ψ) z) =
      -(∫ z in halfSpace 1, g z 0 * dy ψ z) at hwy
    rw [direction_commute hψ.1, hwy, neg_inj] at hwx
    rw [integral_sub hintx hinty, hwx, sub_self]
  have hins : (∫ z in square, g z 1 * dx ψ z - g z 0 * dy ψ z) =
      ∫ z in square, dx ψ z := by
    apply integral_congr_ae
    filter_upwards [gradient_coordinate_on_square v g hg hw hv 0,
      gradient_coordinate_on_square v g hg hw hv 1] with z h0 h1
    rw [h0, h1, Y_unit_zero, Y_unit_one, one_mul, zero_mul, sub_zero]
  have hsplit := setIntegral_union
    (f := fun z => g z 1 * dx ψ z - g z 0 * dy ψ z)
    (disjoint_sdiff_right : Disjoint square (halfSpace 1 \ square))
    (halfSpace_open.measurableSet.diff square_open.measurableSet)
    (hint.mono_set square_subset_half) (hint.mono_set sdiff_subset)
  rw [union_comm, sdiff_union_of_subset square_subset_half, hwhole, hins] at hsplit
  linarith

private def horizontal (s : ℝ) : ℝ :=
  Real.smoothTransition (2 * s - 1) * Real.smoothTransition (3 - 2 * s)

private def vertical (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t - 1) * Real.smoothTransition (3 - 4 * t)

private def bump (z : Plane) : ℝ := horizontal (X z) * vertical (Y z)

private lemma horizontal_smooth : ContDiff ℝ smoothOrder horizontal := by
  unfold horizontal
  fun_prop

private lemma vertical_smooth : ContDiff ℝ smoothOrder vertical := by
  unfold vertical
  fun_prop

private lemma bump_smooth : ContDiff ℝ smoothOrder bump := by
  unfold bump
  exact (horizontal_smooth.comp X.contDiff).mul (vertical_smooth.comp Y.contDiff)

private lemma bump_tsupport :
    tsupport bump ⊆ X ⁻¹' Icc (1/2) (3/2) ∩ Y ⁻¹' Icc (1/4) (3/4) := by
  apply closure_minimal _ ((isClosed_Icc.preimage X.continuous).inter
    (isClosed_Icc.preimage Y.continuous))
  intro z hz
  change X z ∈ Icc (1/2) (3/2) ∧ Y z ∈ Icc (1/4) (3/4)
  by_contra hn
  apply hz
  unfold bump horizontal vertical
  rw [not_and_or] at hn
  rcases hn with h | h
  · rw [mem_Icc, not_and_or] at h
    rcases h with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (show 2 * X z - 1 ≤ 0 by linarith),
        zero_mul, zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (show 3 - 2 * X z ≤ 0 by linarith),
        mul_zero, zero_mul]
  · rw [mem_Icc, not_and_or] at h
    rcases h with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (show 4 * Y z - 1 ≤ 0 by linarith),
        zero_mul, mul_zero]
    · rw [Real.smoothTransition.zero_of_nonpos (show 3 - 4 * Y z ≤ 0 by linarith),
        mul_zero, mul_zero]

private lemma bump_test : IsTestFunction bump := by
  refine ⟨bump_smooth, ?_, ?_⟩
  · apply (isCompact_closedBall (0 : Plane) 2).of_isClosed_subset isClosed_closure
    intro z hz
    have h := bump_tsupport hz
    change X z ∈ Icc (1/2) (3/2) ∧ Y z ∈ Icc (1/4) (3/4) at h
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [plane_norm_sq z, norm_nonneg z, h.1.1, h.1.2, h.2.1, h.2.2,
      mul_nonneg (show 0 ≤ X z by linarith [h.1.1]) (sub_nonneg.mpr h.1.2),
      mul_nonneg (show 0 ≤ Y z by linarith [h.2.1]) (sub_nonneg.mpr h.2.2)]
  · intro z hz
    have h := (bump_tsupport hz).2
    change (1/4 : ℝ) ≤ Y z ∧ Y z ≤ 3/4 at h
    change 0 < Y z
    linarith [h.1]

private lemma dx_bump (z : Plane) :
    dx bump z = deriv horizontal (X z) * vertical (Y z) := by
  have hh := (horizontal_smooth.differentiable (by simp) (X z)).hasDerivAt.comp_hasFDerivAt
    z X.hasFDerivAt
  have hv := (vertical_smooth.differentiable (by simp) (Y z)).hasDerivAt.comp_hasFDerivAt
    z Y.hasFDerivAt
  change fderiv ℝ ((horizontal ∘ (X : Plane → ℝ)) * (vertical ∘ (Y : Plane → ℝ)))
    z (unit 0) = _
  rw [(hh.mul hv).fderiv]
  simp [ContinuousLinearMap.smul_apply, X_unit_zero, Y_unit_zero, mul_comm]

private lemma horizontal_deriv_nonneg {s : ℝ} (hs : s < 1) : 0 ≤ deriv horizontal s := by
  let ramp : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1)
  have hr : horizontal =ᶠ[𝓝 s] ramp := by
    filter_upwards [Iio_mem_nhds hs] with t ht
    change t < 1 at ht
    simp [horizontal, ramp, Real.smoothTransition.one_of_one_le
      (show 1 ≤ 3 - 2 * t by linarith)]
  rw [hr.deriv_eq]
  exact (Real.smoothTransition.monotone.comp (fun a b hab => by
    change 2 * a - 1 ≤ 2 * b - 1
    linarith)).deriv_nonneg

private lemma bump_pairing_pos : 0 < ∫ z in square, dx bump z := by
  have hc : Continuous (dx bump) := (direction_smooth bump_smooth 0).continuous
  have hi : IntegrableOn (dx bump) square :=
    (hc.integrable_of_hasCompactSupport (direction_test bump_test 0).2.1).integrableOn
  have hn : 0 ≤ᵐ[volume.restrict square] dx bump := by
    filter_upwards [ae_restrict_mem square_open.measurableSet] with z hz
    have hx : X z < 1 := hz.1.2
    rw [dx_bump]
    exact mul_nonneg (horizontal_deriv_nonneg hx)
      (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
  rw [setIntegral_pos_iff_support_of_nonneg_ae hn hi]
  let U := {z | 0 < dx bump z} ∩ square
  have ho : IsOpen U := (isOpen_lt continuous_const hc).inter square_open
  have hne : U.Nonempty := by
    obtain ⟨c, hcin, hder⟩ := exists_deriv_eq_slope horizontal
      (show (1/2 : ℝ) < 1 by norm_num) horizontal_smooth.continuous.continuousOn
      (horizontal_smooth.differentiable (by simp [smoothOrder])).differentiableOn
    have h0 : horizontal (1/2) = 0 := by norm_num [horizontal]
    have h1 : horizontal 1 = 1 := by norm_num [horizontal]
    have hmid : vertical (1/2) = 1 := by norm_num [vertical]
    have hcd : 0 < deriv horizontal c := by rw [hder, h0, h1]; norm_num
    refine ⟨pt c (1/2), ?_, ?_⟩
    · change 0 < dx bump (pt c (1/2))
      rw [dx_bump, X_pt, Y_pt, hmid, mul_one]
      exact hcd
    · change X (pt c (1/2)) ∈ Ioo 0 1 ∧ Y (pt c (1/2)) ∈ Ioo 0 1
      rw [X_pt, Y_pt]
      exact ⟨⟨by linarith [hcin.1], hcin.2⟩, by constructor <;> norm_num⟩
  exact (ho.measure_pos volume hne).trans_le (measure_mono
    (fun z hz => ⟨(show 0 < dx bump z from hz.1).ne', hz.2⟩))

private lemma exterior_eq : halfSpace 1 \ region = halfSpace 1 \ square := by
  rw [square_half_region]
  ext z
  simp only [Set.mem_sdiff, mem_inter_iff]
  tauto

private lemma exterior_energy_floor :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (v : Plane → ℝ) (g : Plane → Plane),
      MemLp g 2 (volume.restrict (halfSpace 1)) → HasWeakGradient v g →
      (∀ z ∈ square, v z = Y z) →
      ¬ (∫⁻ z in halfSpace 1 \ region, ENNReal.ofReal (‖g z‖ ^ (2 : ℝ))) <
        ENNReal.ofReal ε := by
  let μ := volume.restrict (halfSpace 1 \ square)
  let W : Plane → ℝ := fun z => ‖dx bump z‖ + ‖dy bump z‖
  let k := ∫ z in square, dx bump z
  let B := Real.sqrt (∫ z, W z ^ 2 ∂μ)
  have hW (z : Plane) : 0 ≤ W z := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hWlp : MemLp W 2 μ :=
    ((direction_smooth bump_smooth 0).continuous.memLp_of_hasCompactSupport
      (direction_test bump_test 0).2.1).norm.add
    ((direction_smooth bump_smooth 1).continuous.memLp_of_hasCompactSupport
      (direction_test bump_test 1).2.1).norm
  have hk : 0 < k := bump_pairing_pos
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hB' : 0 < B + 1 := by linarith
  have hdiv : 0 < k / (B + 1) := div_pos hk hB'
  refine ⟨(k / (B + 1)) ^ 2, sq_pos_of_pos hdiv, ?_⟩
  intro v g hg hw hv henergy
  rw [exterior_eq] at henergy
  have hgμ : MemLp g 2 μ :=
    hg.mono_measure (Measure.restrict_mono_set volume sdiff_subset)
  let I := ∫ z, ‖g z‖ ^ 2 ∂μ
  have hI : I < (k / (B + 1)) ^ 2 := by
    change (∫ z, ‖g z‖ ^ 2 ∂μ) < _
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg ‖g z‖)
      (hgμ.1.norm.pow 2)]
    simp only [Real.rpow_two] at henergy
    exact ENNReal.toReal_lt_of_lt_ofReal henergy
  have hI₀ : 0 ≤ I := integral_nonneg (fun _ => sq_nonneg _)
  have hroots : Real.sqrt I < k / (B + 1) := by
    have h := Real.sqrt_lt_sqrt hI₀ hI
    rwa [Real.sqrt_sq hdiv.le] at h
  have hlt : Real.sqrt I * B < k :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)).trans_lt
      ((lt_div_iff₀ hB').mp hroots)
  have hHolder : (∫ z, ‖g z‖ * W z ∂μ) ≤ Real.sqrt I * B := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all μ fun z => norm_nonneg (g z)) (ae_of_all μ hW)
      (by simpa using hgμ.norm) (by simpa using hWlp)
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h
  have hcurl := curl_obstruction v g hg hw hv bump bump_test
  have hbound :
      ‖∫ z, (g z 1 * dx bump z - g z 0 * dy bump z) ∂μ‖ ≤ ∫ z, ‖g z‖ * W z ∂μ := by
    refine norm_integral_le_of_norm_le (hgμ.norm.integrable_mul hWlp) (ae_of_all μ ?_)
    intro z
    calc
      ‖g z 1 * dx bump z - g z 0 * dy bump z‖ ≤
          ‖g z 1‖ * ‖dx bump z‖ + ‖g z 0‖ * ‖dy bump z‖ := by
        simpa only [norm_mul] using norm_sub_le (g z 1 * dx bump z) (g z 0 * dy bump z)
      _ ≤ ‖g z‖ * ‖dx bump z‖ + ‖g z‖ * ‖dy bump z‖ :=
        add_le_add
          (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (g z) 1) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (g z) 0) (norm_nonneg _))
      _ = ‖g z‖ * W z := (mul_add _ _ _).symm
  change (∫ z, (g z 1 * dx bump z - g z 0 * dy bump z) ∂μ) = -k at hcurl
  rw [hcurl, norm_neg, Real.norm_of_nonneg hk.le] at hbound
  exact (hbound.trans hHolder).not_gt hlt

end
end OMA

open OMA OMA.S_mo_197844

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_197844.main) := by
  intro h
  obtain ⟨ε, hε, hfloor⟩ := exterior_energy_floor
  have hroof : ∃ K : NNReal, LipschitzWith K roof := ⟨0, LipschitzWith.const 1⟩
  obtain ⟨v, g, hs, hv, henergy⟩ :=
    h 1 baseInterval roof base_nonempty base_open base_convex base_bounded
      (fun _ => by norm_num [roof]) hroof region_bounded Y Y.contDiff.contDiffOn
      (fun z _ hz => (height_eq z).symm.trans hz) 2 (by norm_num) ε hε
  exact hfloor v g (by simpa using hs.2.1) hs.2.2.1
    (fun z hz => hv z (square_subset_region hz)) henergy
