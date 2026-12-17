import OMAStatements.S_mo_412149

open Set Filter Topology OMA.S_mo_412149
open scoped ContDiff InnerProductSpace Manifold

noncomputable section
namespace Neumann
variable {Ω U V : Set Euclidean3} {x : Euclidean3} {ρ σ g u : Euclidean3 → ℝ}

lemma domain_iff (h : LocalDefiningFunction Ω x U ρ) {y : Euclidean3} (hy : y ∈ U) :
    y ∈ Ω ↔ ρ y < 0 := by
  have e := Set.ext_iff.mp h.2.2.2.2.2 y
  simpa [hy] using e

lemma boundary_zero (ho : IsOpen Ω) (h : LocalDefiningFunction Ω x U ρ)
    {y : Euclidean3} (hy : y ∈ frontier Ω) (hu : y ∈ U) : ρ y = 0 := by
  rw [ho.frontier_eq] at hy
  refine le_antisymm (le_of_not_gt fun hp => ?_) (not_lt.mp (mt (domain_iff h hu).mpr hy.2))
  have hc := h.2.2.1.continuousOn.continuousAt (h.1.mem_nhds hu)
  obtain ⟨z, hz, hzU, hzρ⟩ := ((mem_closure_iff_frequently.mp hy.1).and_eventually
    ((eventually_mem_set.mpr (h.1.mem_nhds hu)).and (hc.eventually (lt_mem_nhds hp)))).exists
  exact (domain_iff h hzU |>.mp hz).not_ge hzρ.le

lemma derivative_normal (ρ : Euclidean3 → ℝ) (x v : Euclidean3) :
    fderiv ℝ ρ x v =
      ‖gradient ρ x‖ * ⟪NormedSpace.normalize (gradient ρ x), v⟫_ℝ := by
  rw [← inner_gradient_left, ← real_inner_smul_left, NormedSpace.norm_smul_normalize]

lemma slope_normal (h : LocalDefiningFunction Ω x U ρ) (v : Euclidean3) :
    Tendsto (fun t : ℝ => t⁻¹ * ρ (x + t • v)) (𝓝[>] 0)
      (𝓝 (‖gradient ρ x‖ * ⟪NormedSpace.normalize (gradient ρ x), v⟫_ℝ)) := by
  have hd := (h.2.2.1.contDiffAt (h.1.mem_nhds h.2.1)).differentiableAt (by simp)
  simpa only [h.2.2.2.1, sub_zero, smul_eq_mul, derivative_normal ρ x v] using
    (hd.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right

lemma same_normal (h : LocalDefiningFunction Ω x U ρ) (k : LocalDefiningFunction Ω x V σ) :
    NormedSpace.normalize (gradient ρ x) = NormedSpace.normalize (gradient σ x) := by
  let a := NormedSpace.normalize (gradient ρ x)
  let b := NormedSpace.normalize (gradient σ x)
  have ha : ‖a‖ = 1 := NormedSpace.norm_normalize h.2.2.2.2.1
  have hb : ‖b‖ = 1 := NormedSpace.norm_normalize k.2.2.2.2.1
  change a = b
  by_contra hab
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab))
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm a b, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, hb] at hp
  have ha' : 0 < ⟪a, a - b⟫_ℝ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, ha]
    linarith
  have hb' : ⟪b, a - b⟫_ℝ < 0 := by
    rw [inner_sub_right, real_inner_comm a b, real_inner_self_eq_norm_sq, hb]
    linarith
  have h1 := (slope_normal h (a - b)).eventually
    (lt_mem_nhds (mul_pos (norm_pos_iff.mpr h.2.2.2.2.1) ha'))
  have h2 := (slope_normal k (a - b)).eventually
    (gt_mem_nhds (mul_neg_of_pos_of_neg (norm_pos_iff.mpr k.2.2.2.2.1) hb'))
  have hc : Tendsto (fun t : ℝ => x + t • (a - b)) (𝓝[>] 0) (𝓝 x) := by
    have hc' : Continuous (fun t : ℝ => x + t • (a - b)) := by fun_prop
    simpa using (hc'.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have ht0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht1, ht2, hu, hv⟩ := (ht0.and
    (h1.and (h2.and (hc.eventually (eventually_mem_set.mpr
      (inter_mem (h.1.mem_nhds h.2.1) (k.1.mem_nhds k.2.1))))))).exists
  have ht' : 0 < t⁻¹ := inv_pos.mpr ht
  have hm := (domain_iff k hv).mpr (neg_of_mul_neg_right ht2 ht'.le)
  exact ht1.not_ge (mul_neg_of_pos_of_neg ht' ((domain_iff h hu).mp hm)).le

def NormalData (Ω : Set Euclidean3) (g u : Euclidean3 → ℝ) : Prop :=
  ∀ x ∈ frontier Ω, ∀ U ρ, LocalDefiningFunction Ω x U ρ →
    fderiv ℝ u x (gradient ρ x) = ‖gradient ρ x‖ * g x

lemma normalData_iff (hd : IsSmoothBoundedDomain Ω) :
    NormalData Ω g u ↔ ∀ x ∈ frontier Ω, ∃ U ρ, LocalDefiningFunction Ω x U ρ ∧
      fderiv ℝ u x (NormedSpace.normalize (gradient ρ x)) = g x := by
  constructor
  · intro hu y hy
    obtain ⟨W, f, hf⟩ := hd.2.2.2 y hy
    refine ⟨W, f, hf, ?_⟩
    rw [NormedSpace.normalize, map_smul, hu y hy W f hf, smul_eq_mul,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hf.2.2.2.2.1)]
  · intro hu y hy W f hf
    obtain ⟨Z, p, hp, he⟩ := hu y hy
    rw [← same_normal hf hp] at he
    calc
      _ = fderiv ℝ u y (‖gradient f y‖ • NormedSpace.normalize (gradient f y)) := by simp
      _ = _ := by rw [map_smul, he, smul_eq_mul]

end Neumann
end

open Set Filter Topology OMA.S_mo_412149
open scoped ContDiff InnerProductSpace Manifold

noncomputable section
namespace Neumann
variable {Ω U V : Set Euclidean3} {x : Euclidean3} {ρ σ g u : Euclidean3 → ℝ}

set_option maxHeartbeats 650000 in
lemma inverse_patch {F : Euclidean3 → Euclidean3} (ho : IsOpen U) (hx : x ∈ U)
    (hs : ContDiffOn ℝ ∞ F U) (hz : F x = 0)
    (hd : HasFDerivAt F (ContinuousLinearMap.id ℝ Euclidean3) x) :
    ∃ (e : OpenPartialHomeomorph Euclidean3 Euclidean3) (r : ℝ),
      0 < r ∧ (⇑e = F) ∧ x ∈ e.source ∧ e.source ⊆ U ∧
      e.target = Metric.ball 0 r ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hunit : IsUnit (fderiv ℝ F x) := by
    rw [hd.fderiv]
    exact isUnit_one
  have hc := (hs.continuousOn_fderiv_of_isOpen ho (by simp)).continuousAt (ho.mem_nhds hx)
  obtain ⟨W, hw, hwo, hxw⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx)
    (hc.preimage_mem_nhds (Units.isOpen.mem_nhds hunit)))
  have hfx := hs.contDiffAt (ho.mem_nhds hx)
  have hd' : HasFDerivAt F
      ((ContinuousLinearEquiv.refl ℝ Euclidean3) : Euclidean3 →L[ℝ] Euclidean3) x := hd
  let f := hfx.toOpenPartialHomeomorph F hd' (by simp)
  let b := f.restrOpen W hwo
  have hbx : x ∈ b.source := ⟨hfx.mem_toOpenPartialHomeomorph_source hd' (by simp), hxw⟩
  have hb0 : b x = 0 := hz
  have ht := b.map_source hbx
  rw [hb0] at ht
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp b.open_target 0 ht
  let e := (b.symm.restrOpen (Metric.ball 0 r) Metric.isOpen_ball).symm
  have htarget : e.target = Metric.ball 0 r := inter_eq_self_of_subset_right hball
  have hsource : e.source ⊆ W := fun _ hy => hy.1.2
  have hex : x ∈ e.source := by
    have hh : b x ∈ e.target := by rw [htarget, hb0]; exact Metric.mem_ball_self hr
    have hi : b.symm (b x) ∈ e.source := e.map_target hh
    rwa [b.left_inv hbx] at hi
  refine ⟨e, r, hr, rfl, hex, fun y hy => (hw (hsource hy)).1, htarget, ?_⟩
  intro z hz'
  have he := hw (hsource (e.map_target hz'))
  have hf := hs.contDiffAt (ho.mem_nhds he.1)
  have hu : IsUnit (fderiv ℝ F (e.symm z)) := he.2
  obtain ⟨v, hv⟩ := hu
  have hder : HasFDerivAt F
      ((ContinuousLinearEquiv.ofUnit v) : Euclidean3 →L[ℝ] Euclidean3) (e.symm z) := by
    change HasFDerivAt F v.val _
    rw [hv]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  exact (e.contDiffAt_symm hz' hder hf).contDiffWithinAt

structure FlatChart (Ω : Set Euclidean3) (x : Euclidean3) where
  e : OpenPartialHomeomorph Euclidean3 Euclidean3
  D : Euclidean3 →L[ℝ] ℝ
  r : ℝ
  positive : 0 < r
  source : x ∈ e.source
  center : e x = 0
  target : e.target = Metric.ball 0 r
  smooth : ContDiffOn ℝ ∞ e e.source
  inverse : ContDiffOn ℝ ∞ e.symm e.target
  onto : Function.Surjective D
  side : e.IsImage Ω (D ⁻¹' Iio 0)

lemma flatten (h : LocalDefiningFunction Ω x U ρ) : Nonempty (FlatChart Ω x) := by
  let D := fderiv ℝ ρ x
  let v := (‖gradient ρ x‖ ^ 2)⁻¹ • gradient ρ x
  have hv : D v = 1 := by
    unfold v D
    rw [map_smul, smul_eq_mul, ← inner_gradient_left, real_inner_self_eq_norm_sq,
      inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr h.2.2.2.2.1))]
  let F := fun y => y - x + (ρ y - D (y - x)) • v
  have heq (y) : D (F y) = ρ y := by
    simp only [F, map_add, map_smul, smul_eq_mul, hv, mul_one, add_sub_cancel]
  have hz : F x = 0 := by simp [F, h.2.2.2.1]
  have hs : ContDiffOn ℝ ∞ F U := by
    have ht : ContDiffOn ℝ ∞ (fun y => y - x) U := contDiffOn_id.sub contDiffOn_const
    exact ht.add ((h.2.2.1.sub (D.contDiff.comp_contDiffOn ht)).smul contDiffOn_const)
  have hd : HasFDerivAt F (ContinuousLinearMap.id ℝ Euclidean3) x := by
    have ht : HasFDerivAt (fun y => y - x) (ContinuousLinearMap.id ℝ Euclidean3) x :=
      (hasFDerivAt_id _).sub_const x
    have hρ : HasFDerivAt ρ D x :=
      ((h.2.2.1.contDiffAt (h.1.mem_nhds h.2.1)).differentiableAt (by simp)).hasFDerivAt
    have hD : HasFDerivAt (fun y => D (y - x)) D x := D.hasFDerivAt.comp x ht
    have hd0 : HasFDerivAt (fun y => ρ y - D (y - x)) (0 : Euclidean3 →L[ℝ] ℝ) x := by
      simpa only [sub_self] using! hρ.sub hD
    simpa [F, Pi.add_def] using ht.add (hd0.smul_const v)
  obtain ⟨e, r, hr, hF, hx, hU, ht, hi⟩ := inverse_patch h.1 h.2.1 hs hz hd
  refine ⟨⟨e, D, r, hr, hx, by rw [hF, hz], ht, by rw [hF]; exact hs.mono hU,
    hi, fun t => ⟨t • v, by rw [map_smul, hv, smul_eq_mul, mul_one]⟩, ?_⟩⟩
  intro y hy
  change D (e y) < 0 ↔ y ∈ Ω
  rw [hF, heq, domain_iff h (hU hy)]

lemma FlatChart.boundary (c : FlatChart Ω x) :
    c.e.IsImage (frontier Ω) (c.D ⁻¹' {0}) := by
  have h := c.side.frontier
  rwa [← (c.D.isOpenMap c.onto).preimage_frontier_eq_frontier_preimage c.D.continuous,
    frontier_Iio] at h

lemma FlatChart.closedSide (c : FlatChart Ω x) :
    c.e.IsImage (closure Ω) (c.D ⁻¹' Iic 0) := by
  have h := c.side.closure
  rwa [← (c.D.isOpenMap c.onto).preimage_closure_eq_closure_preimage c.D.continuous,
    closure_Iio] at h

end Neumann
end

open Set Filter Topology OMA.S_mo_412149
open scoped ContDiff InnerProductSpace Manifold

noncomputable section
namespace Neumann
variable {Ω U V : Set Euclidean3} {x : Euclidean3} {ρ σ g u : Euclidean3 → ℝ}

variable {K : Set Euclidean3}

lemma finite_partition (hK : IsCompact K) (W : K → Set Euclidean3)
    (ho : ∀ i, IsOpen (W i)) (hw : ∀ i, i.val ∈ W i) :
    ∃ (s : Finset K) (p : s → Euclidean3 → ℝ),
      (∀ i, ContDiff ℝ ∞ (p i)) ∧ (∀ i, tsupport (p i) ⊆ W i.val) ∧
      (∀ i x, 0 ≤ p i x) ∧ ∀ x ∈ K, ∑ i, p i x = 1 := by
  classical
  have hc : K ⊆ ⋃ i, W i := fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hw ⟨y, hy⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover W ho hc
  have hsub : K ⊆ ⋃ i : s, W i.val := by
    intro y hy
    obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp (hs hy)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hiy⟩
  obtain ⟨p, hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Euclidean3)
    hK.isClosed (fun i : s => W i.val) (fun i => ho i.val) hsub
  refine ⟨s, fun i => p i, fun i => contMDiff_iff_contDiff.mp (p i).contMDiff,
    hp, p.nonneg, fun y hy => ?_⟩
  simpa only [finsum_eq_sum_of_fintype] using p.sum_eq_one hy

lemma away_zero {p f : Euclidean3 → ℝ} (hx : x ∉ tsupport p) :
    (fun y => p y * f y) =ᶠ[𝓝 x] (fun _ => 0) := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
  simp [hy]

lemma smooth_piece {p f : Euclidean3 → ℝ} (hp : ContDiff ℝ ∞ p)
    (hs : tsupport p ⊆ U) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (fun y => p y * f y) := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  by_cases hy : y ∈ tsupport p
  · exact hp.contDiffAt.mul (hf.contDiffAt (ho.mem_nhds (hs hy)))
  · exact contDiffAt_const.congr_of_eventuallyEq (away_zero hy)

lemma patch_values (hK : IsCompact K) (f : Euclidean3 → ℝ)
    (hl : ∀ y ∈ K, ∃ W F, IsOpen W ∧ y ∈ W ∧ ContDiffOn ℝ ∞ F W ∧
      EqOn f F (K ∩ W)) :
    ∃ F, ContDiff ℝ ∞ F ∧ EqOn f F K := by
  classical
  choose W F ho hw hf he using fun i : K => hl i.val i.property
  obtain ⟨s, p, hp, hs, _, hone⟩ := finite_partition hK W ho hw
  refine ⟨fun y => ∑ i : s, p i y * F i.val y, ContDiff.sum
    (fun i _ => smooth_piece (hp i) (hs i) (ho i.val) (hf i.val)), ?_⟩
  intro y hy
  change f y = ∑ i : s, p i y * F i.val y
  calc
    f y = (∑ i : s, p i y) * f y := by rw [hone y hy, one_mul]
    _ = _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hit : y ∈ tsupport (p i)
      · rw [he i.val ⟨hy, hs i hit⟩]
      · have hz : p i y = 0 := (notMem_tsupport_iff_eventuallyEq.mp hit).eq_of_nhds
        rw [hz, zero_mul, zero_mul]

lemma compact_closure (hd : IsSmoothBoundedDomain Ω) : IsCompact (closure Ω) :=
  hd.2.2.1.isCompact_closure

lemma compact_boundary (hd : IsSmoothBoundedDomain Ω) : IsCompact (frontier Ω) :=
  (compact_closure hd).of_isClosed_subset isClosed_frontier frontier_subset_closure

lemma extend_data (hd : IsSmoothBoundedDomain Ω) (hg : SmoothBoundaryData Ω g) :
    ∃ G, ContDiff ℝ ∞ G ∧ EqOn g G (frontier Ω) :=
  patch_values (compact_boundary hd) g hg

end Neumann
end

open Set Filter Topology OMA.S_mo_412149
open scoped ContDiff InnerProductSpace Manifold

noncomputable section
namespace Neumann
variable {Ω U V : Set Euclidean3} {x : Euclidean3} {ρ σ g u : Euclidean3 → ℝ}

open MeasureTheory
open scoped NNReal

abbrev plane (c : FlatChart Ω x) := LinearMap.ker c.D.toLinearMap

lemma plane_dimension (c : FlatChart Ω x) : Module.finrank ℝ (plane c) = 2 := by
  have h := c.D.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr c.onto, finrank_top, Module.finrank_self,
    finrank_euclideanSpace_fin] at h
  unfold plane
  omega

lemma plane_haar (c : FlatChart Ω x) :
    (Measure.hausdorffMeasure 2 : Measure (plane c)).IsAddHaarMeasure := by
  simpa only [plane_dimension c, Nat.cast_ofNat] using
    isAddHaarMeasure_hausdorffMeasure (E := plane c)

lemma plane_disk_finite (c : FlatChart Ω x) :
    (Measure.hausdorffMeasure 2 : Measure Euclidean3)
      ((plane c : Set Euclidean3) ∩ Metric.ball 0 c.r) < ⊤ := by
  have := plane_haar c
  have hi : Isometry (Subtype.val : plane c → Euclidean3) := isometry_subtype_coe
  have hm := (isCompact_closedBall (0 : plane c) c.r).measure_lt_top
    (μ := Measure.hausdorffMeasure 2)
  rw [← hi.hausdorffMeasure_image (Or.inl (by norm_num : (0 : ℝ) ≤ 2))] at hm
  refine lt_of_le_of_lt (measure_mono ?_) hm
  rintro z ⟨hz, hz'⟩
  exact ⟨⟨z, hz⟩, Metric.mem_closedBall.mpr (Metric.mem_ball.mp hz').le, rfl⟩

lemma hausdorff_finite (hd : IsSmoothBoundedDomain Ω) :
    Measure.hausdorffMeasure 2 (frontier Ω) < ⊤ := by
  apply (compact_boundary hd).measure_lt_top_of_nhdsWithin
  intro y hy
  obtain ⟨A, f, hf⟩ := hd.2.2.2 y hy
  obtain ⟨c⟩ := flatten hf
  have h0 := c.e.map_source c.source
  have hinv := c.inverse.contDiffAt (c.e.open_target.mem_nhds h0)
  obtain ⟨K, T, hT, hL⟩ := (hinv.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
  let P := (plane c : Set Euclidean3) ∩ Metric.ball 0 c.r
  have hn := (c.e.continuousAt c.source).preimage_mem_nhds hT
  refine ⟨frontier Ω ∩ (c.e.source ∩ c.e ⁻¹' T), inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (inter_mem (c.e.open_source.mem_nhds c.source) hn)), ?_⟩
  have hs : frontier Ω ∩ (c.e.source ∩ c.e ⁻¹' T) ⊆ c.e.symm '' (T ∩ P) := by
    rintro z ⟨hz, hs, ht⟩
    refine ⟨c.e z, ⟨ht, (c.boundary hs).mpr hz, ?_⟩, c.e.left_inv hs⟩
    rw [← c.target]
    exact c.e.map_source hs
  apply lt_of_le_of_lt (measure_mono hs)
  apply lt_of_le_of_lt ((hL.mono inter_subset_left).hausdorffMeasure_image_le (by norm_num))
  exact ENNReal.mul_lt_top (by finiteness)
    (lt_of_le_of_lt (measure_mono inter_subset_right) (plane_disk_finite c))

lemma surface_finite (hd : IsSmoothBoundedDomain Ω) :
    surfaceMeasure (frontier Ω) < ⊤ := by
  rw [surfaceMeasure, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hausdorff_finite hd)

lemma plane_disk_positive (c : FlatChart Ω x) {r : ℝ} (hr : 0 < r) :
    0 < (Measure.hausdorffMeasure 2 : Measure Euclidean3)
      ((plane c : Set Euclidean3) ∩ Metric.ball 0 r) := by
  have := plane_haar c
  have hi : Isometry (Subtype.val : plane c → Euclidean3) := isometry_subtype_coe
  have hm := Metric.isOpen_ball.measure_pos (μ := Measure.hausdorffMeasure 2)
    (Metric.nonempty_ball.mpr hr : (Metric.ball (0 : plane c) r).Nonempty)
  rw [← hi.hausdorffMeasure_image (Or.inl (by norm_num : (0 : ℝ) ≤ 2))] at hm
  refine lt_of_lt_of_le hm (measure_mono ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z.property, hz⟩

lemma surface_positive (hd : IsSmoothBoundedDomain Ω) (hx : x ∈ frontier Ω) (hU : U ∈ 𝓝 x) :
    0 < surfaceMeasure (frontier Ω ∩ U) := by
  obtain ⟨A, f, hf⟩ := hd.2.2.2 x hx
  obtain ⟨c⟩ := flatten hf
  have hc := c.smooth.contDiffAt (c.e.open_source.mem_nhds c.source)
  obtain ⟨K, T, hT, hL⟩ := (hc.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
  have h0 : 0 ∈ c.e.target := c.center ▸ c.e.map_source c.source
  have hx0 : c.e.symm 0 = x := by rw [← c.center, c.e.left_inv c.source]
  have hn : c.e.symm ⁻¹' (U ∩ T) ∈ 𝓝 0 :=
    (c.e.symm.continuousAt h0).preimage_mem_nhds (by rw [hx0]; exact inter_mem hU hT)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (c.e.open_target.mem_nhds h0) hn)
  have hs : (plane c : Set Euclidean3) ∩ Metric.ball 0 r ⊆
      c.e '' ((frontier Ω ∩ U) ∩ T) := by
    rintro z ⟨hz, hb⟩
    obtain ⟨ht, hu, htz⟩ := hball hb
    exact ⟨c.e.symm z, ⟨⟨(c.boundary.symm ht).mpr hz, hu⟩, htz⟩, c.e.right_inv ht⟩
  rw [surfaceMeasure, Measure.smul_apply, smul_eq_mul]
  apply ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  apply ne_of_gt
  by_contra! h
  have hzero : Measure.hausdorffMeasure 2 ((frontier Ω ∩ U) ∩ T) = 0 :=
    measure_mono_null inter_subset_left (nonpos_iff_eq_zero.mp h)
  have hle := (measure_mono hs).trans
    ((hL.mono inter_subset_right).hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2))
  rw [hzero, mul_zero] at hle
  exact (plane_disk_positive c hr).not_ge hle

lemma flux_zero_iff (g : Euclidean3 → ℝ) (S : Set Euclidean3) :
    (∫ y in S, g y ∂surfaceMeasure) = 0 ↔
      (∫ y in S, g y ∂Measure.euclideanHausdorffMeasure 2) = 0 := by
  rw [surfaceMeasure, Measure.euclideanHausdorffMeasure_def, Measure.restrict_smul,
    Measure.restrict_smul, integral_smul_measure, integral_smul_nnreal_measure,
    ENNReal.toReal_ofReal (by positivity)]
  simp [smul_eq_mul, NNReal.smul_def, Real.pi_ne_zero]
  exact fun he => (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero 2 he).elim

end Neumann
end

open Set Filter Topology OMA.S_mo_412149
open scoped ContDiff InnerProductSpace Manifold

noncomputable section
namespace Neumann
variable {Ω U V : Set Euclidean3} {x : Euclidean3} {ρ σ g u : Euclidean3 → ℝ}

lemma smooth_gradient (ho : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ U) :
    ContDiffOn ℝ ∞ (gradient ρ) U := by
  let L : StrongDual ℝ Euclidean3 →L[ℝ] Euclidean3 :=
    (InnerProductSpace.toDual ℝ Euclidean3).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact L.contDiff.comp_contDiffOn (hρ.fderiv_of_isOpen ho (by simp))

end Neumann
end

open Set Filter Topology OMA.S_mo_412149
open scoped ContDiff InnerProductSpace Manifold

noncomputable section
namespace Neumann
variable {Ω U V : Set Euclidean3} {x : Euclidean3} {ρ σ g u : Euclidean3 → ℝ}

open MeasureTheory

lemma energy_riesz {T H : Type*} [AddCommGroup T] [Module ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (D : T →ₗ[ℝ] H) (L : T →ₗ[ℝ] ℝ)
    (hb : ∃ C : ℝ, ∀ f, ‖L f‖ ≤ C * ‖D f‖) :
    ∃ w ∈ closure (range D), ∀ f, ⟪w, D f⟫_ℝ = L f := by
  let K := (LinearMap.range D).topologicalClosure
  have : CompleteSpace K := (LinearMap.range D).isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨A, hA, _⟩ := exists_extension_norm_eq _ (L.compLeftInverse D)
  let v := (InnerProductSpace.toDual ℝ H).symm A
  refine ⟨K.starProjection v, K.starProjection_apply_mem v, fun f => ?_⟩
  have hf : D f ∈ K := subset_closure (show D f ∈ range D from ⟨f, rfl⟩)
  have he := K.starProjection_inner_eq_zero v (D f) hf
  rw [inner_sub_left, sub_eq_zero] at he
  rw [← he]
  exact (InnerProductSpace.toDual_symm_apply).trans
    ((hA ⟨D f, LinearMap.mem_range_self D f⟩).trans
      (L.compLeftInverse_apply_of_bdd D hb f _ rfl))

def smoothTests : Submodule ℝ (Euclidean3 → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := by exact (contDiff_const (c := (0 : ℝ)) : ContDiff ℝ ∞ (fun _ : Euclidean3 => (0 : ℝ)))
  add_mem' := fun {f g} hf hg => (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ g from hg)
  smul_mem' := fun c f hf => (contDiff_const (c := c)).smul (show ContDiff ℝ ∞ f from hf)

lemma test_smooth (f : smoothTests) : ContDiff ℝ ∞ f.val := f.property

abbrev FieldSpace (Ω : Set Euclidean3) :=
  Lp Euclidean3 2 (volume.restrict Ω)

lemma gradient_mem (hd : IsSmoothBoundedDomain Ω) (f : smoothTests) :
    MemLp (gradient f.val) 2 (volume.restrict Ω) := by
  have hc : Continuous (gradient f.val) :=
    continuousOn_univ.mp (smooth_gradient isOpen_univ (test_smooth f).contDiffOn).continuousOn
  have : IsFiniteMeasure (volume.restrict Ω) := by
    exact ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
              exact hd.2.2.1.measure_lt_top⟩
  obtain ⟨C, hC⟩ := (compact_closure hd).exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable C <|
    (ae_restrict_mem hd.1.measurableSet).mono fun y hy => hC y (subset_closure hy)

lemma grad_add (f k : smoothTests) :
    gradient (f + k).val = gradient f.val + gradient k.val := by
  funext y
  have h := ((test_smooth f).differentiable (by simp) y).hasFDerivAt.add
    ((test_smooth k).differentiable (by simp) y).hasFDerivAt
  apply ext_inner_right ℝ
  intro v
  change ⟪gradient (f.val + k.val) y, v⟫_ℝ = ⟪gradient f.val y + gradient k.val y, v⟫_ℝ
  rw [inner_add_left, inner_gradient_left, inner_gradient_left, inner_gradient_left, h.fderiv]
  rfl

lemma grad_smul (c : ℝ) (f : smoothTests) :
    gradient (c • f).val = c • gradient f.val := by
  funext y
  have h := ((test_smooth f).differentiable (by simp) y).hasFDerivAt.const_mul c
  apply ext_inner_right ℝ
  intro v
  change ⟪gradient (fun z => c * f.val z) y, v⟫_ℝ = ⟪c • gradient f.val y, v⟫_ℝ
  rw [real_inner_smul_left, inner_gradient_left, inner_gradient_left, h.fderiv]
  rfl

def gradMap (hd : IsSmoothBoundedDomain Ω) : smoothTests →ₗ[ℝ] FieldSpace Ω where
  toFun f := (gradient_mem hd f).toLp _
  map_add' f k := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congrFun (grad_add f k)))
  map_smul' c f := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congrFun (grad_smul c f)))

def loadMap (hd : IsSmoothBoundedDomain Ω) (hg : IntegrableOn g (frontier Ω) surfaceMeasure) :
    smoothTests →ₗ[ℝ] ℝ where
  toFun f := ∫ y in frontier Ω, g y * f.val y ∂surfaceMeasure
  map_add' f k := by
    have hi (p : smoothTests) := hg.mul_continuousOn
      (test_smooth p).continuous.continuousOn (compact_boundary hd)
    rw [← integral_add (hi f) (hi k)]
    exact integral_congr_ae (Eventually.of_forall fun y => mul_add (g y) (f.val y) (k.val y))
  map_smul' c f := by
    change (∫ y in frontier Ω, g y * (c * f.val y) ∂surfaceMeasure) =
      c * ∫ y in frontier Ω, g y * f.val y ∂surfaceMeasure
    simp_rw [mul_left_comm (g _) c, integral_const_mul]

def WeakGradient (hd : IsSmoothBoundedDomain Ω) (g : Euclidean3 → ℝ) (w : FieldSpace Ω) :=
  w ∈ closure (range (gradMap hd)) ∧
    ∀ f : smoothTests, ⟪w, gradMap hd f⟫_ℝ =
      ∫ y in frontier Ω, g y * f.val y ∂surfaceMeasure

lemma weak_exists (hd : IsSmoothBoundedDomain Ω) (hi : IntegrableOn g (frontier Ω) surfaceMeasure)
    (hb : ∃ C : ℝ, ∀ f : smoothTests,
      ‖∫ y in frontier Ω, g y * f.val y ∂surfaceMeasure‖ ≤ C * ‖gradMap hd f‖) :
    ∃ w, WeakGradient hd g w :=
  energy_riesz (gradMap hd) (loadMap hd hi) hb

end Neumann
end

open Set Filter Topology OMA.S_mo_412149
open scoped ContDiff InnerProductSpace Manifold

noncomputable section
namespace Neumann
variable {Ω U V : Set Euclidean3} {x : Euclidean3} {ρ σ g u : Euclidean3 → ℝ}

open MeasureTheory

def TraceBound (hd : IsSmoothBoundedDomain Ω) : Prop :=
  ∃ C : ℝ, ∀ p : smoothTests, ∃ a : ℝ,
    (∫ y in frontier Ω, ‖p.val y - a‖ ∂surfaceMeasure) ≤ C * ‖gradMap hd p‖

lemma boundary_integrable (hd : IsSmoothBoundedDomain Ω) (hg : Continuous g) :
    IntegrableOn g (frontier Ω) surfaceMeasure :=
  hg.continuousOn.integrableOn_of_subset_isCompact (compact_boundary hd)
    isClosed_frontier.measurableSet Subset.rfl (surface_finite hd).ne

lemma solve_weak (hd : IsSmoothBoundedDomain Ω) (ht : TraceBound hd) (hg : Continuous g)
    (hz : (∫ y in frontier Ω, g y ∂surfaceMeasure) = 0) :
    ∃ w, WeakGradient hd g w := by
  have hi := boundary_integrable hd hg
  obtain ⟨C, hC⟩ := ht
  obtain ⟨M, hM⟩ := (compact_boundary hd).exists_bound_of_continuousOn hg.continuousOn
  apply weak_exists hd hi
  refine ⟨|M| * C, fun p => ?_⟩
  obtain ⟨a, ha⟩ := hC p
  have hp := (test_smooth p).continuous
  have hsub : (∫ y in frontier Ω, g y * (p.val y - a) ∂surfaceMeasure) =
      ∫ y in frontier Ω, g y * p.val y ∂surfaceMeasure := by
    simp_rw [mul_sub]
    rw [integral_sub (f := fun y => g y * p.val y) (g := fun y => g y * a)
      (boundary_integrable hd (hg.mul hp)) (boundary_integrable hd (hg.mul continuous_const)), integral_mul_const, hz, zero_mul, sub_zero]
  rw [← hsub, mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left ha (abs_nonneg M))
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le
    (boundary_integrable hd (continuous_const.mul (hp.sub continuous_const).norm))
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hM y hy).trans (le_abs_self M)) (norm_nonneg _)

end Neumann
end

open Set Filter Topology OMA.S_mo_412149
open scoped ContDiff InnerProductSpace Manifold

noncomputable section
namespace Neumann
variable {Ω U V : Set Euclidean3} {x : Euclidean3} {ρ σ g u : Euclidean3 → ℝ}

lemma product_deriv_zero {a b : Euclidean3 → ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (hz : b x = 0) :
    fderiv ℝ (fun y => a y * b y) x = a x • fderiv ℝ b x := by
  change fderiv ℝ (a * b) x = _
  rw [(ha.hasFDerivAt.mul hb.hasFDerivAt).fderiv, hz, zero_smul, add_zero]

def PrescribedAt (Ω : Set Euclidean3) (g u : Euclidean3 → ℝ) (x : Euclidean3) : Prop :=
  u x = 0 ∧ ∀ U ρ, LocalDefiningFunction Ω x U ρ →
    fderiv ℝ u x (gradient ρ x) = ‖gradient ρ x‖ * g x

lemma local_lift (hd : IsSmoothBoundedDomain Ω) (hg : SmoothBoundaryData Ω g)
    (hx : x ∈ frontier Ω) :
    ∃ W f, IsOpen W ∧ x ∈ W ∧ ContDiffOn ℝ ∞ f W ∧
      ∀ y ∈ frontier Ω ∩ W, PrescribedAt Ω g f y := by
  obtain ⟨A, G, hA, hxA, hG, he⟩ := hg x hx
  obtain ⟨B, r, hr⟩ := hd.2.2.2 x hx
  have hc := smooth_gradient hr.1 hr.2.2.1
  have hn := (hc.continuousOn.continuousAt
    (hr.1.mem_nhds hr.2.1)).eventually_ne hr.2.2.2.2.1
  obtain ⟨W, hw, ho, hxW⟩ := mem_nhds_iff.mp
    (inter_mem (hA.mem_nhds hxA) (inter_mem (hr.1.mem_nhds hr.2.1) hn))
  have hWA : W ⊆ A := fun _ hy => (hw hy).1
  have hWB : W ⊆ B := fun _ hy => (hw hy).2.1
  have hne : ∀ y ∈ W, gradient r y ≠ 0 := fun _ hy => (hw hy).2.2
  let a := fun y => G y / ‖gradient r y‖
  have ha : ContDiffOn ℝ ∞ a W := (hG.mono hWA).div ((hc.mono hWB).norm ℝ hne)
    (fun y hy => norm_ne_zero_iff.mpr (hne y hy))
  have hb := hr.2.2.1.mono hWB
  refine ⟨W, fun y => a y * r y, ho, hxW, ha.mul hb, ?_⟩
  rintro y ⟨hy, hyW⟩
  have hz := boundary_zero hd.1 hr hy (hWB hyW)
  have hr' : LocalDefiningFunction Ω y B r :=
    ⟨hr.1, hWB hyW, hr.2.2.1, hz, hne y hyW, hr.2.2.2.2.2⟩
  refine ⟨mul_eq_zero_of_right _ hz, fun Z q hq => ?_⟩
  have heq : fderiv ℝ r y (gradient q y) = ‖gradient q y‖ * ‖gradient r y‖ := by
    have hn' := NormedSpace.norm_normalize (hne y hyW)
    calc
      _ = fderiv ℝ r y (‖gradient q y‖ • NormedSpace.normalize (gradient q y)) := by simp
      _ = _ := by
        rw [map_smul, smul_eq_mul, same_normal hq hr', derivative_normal,
          real_inner_self_eq_norm_sq, hn', one_pow, mul_one]
  have h1 := (ha.contDiffAt (ho.mem_nhds hyW)).differentiableAt (by simp)
  have h2 := (hb.contDiffAt (ho.mem_nhds hyW)).differentiableAt (by simp)
  rw [product_deriv_zero h1 h2 hz, smul_apply, smul_eq_mul, heq,
    he ⟨hy, hWA hyW⟩]
  dsimp [a]
  rw [mul_comm ‖gradient q y‖, ← mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hne y hyW)),
    mul_comm]

lemma smooth_lift (hd : IsSmoothBoundedDomain Ω) (hg : SmoothBoundaryData Ω g) :
    ∃ f, ContDiff ℝ ∞ f ∧ (∀ y ∈ frontier Ω, f y = 0) ∧ NormalData Ω g f := by
  classical
  choose W F ho hw hf he using fun i : frontier Ω => local_lift hd hg i.property
  obtain ⟨s, p, hp, hs, _, hone⟩ := finite_partition (compact_boundary hd) W ho hw
  let A (i : s) (y : Euclidean3) := p i y * F i.val y
  have hA (i : s) : ContDiff ℝ ∞ (A i) :=
    smooth_piece (hp i) (hs i) (ho i.val) (hf i.val)
  refine ⟨fun y => ∑ i : s, A i y, ContDiff.sum (fun i _ => hA i), ?_, ?_⟩
  · intro y hy
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hit : y ∈ tsupport (p i)
    · exact mul_eq_zero_of_right _ (he i.val y ⟨hy, hs i hit⟩).1
    · exact (away_zero hit).eq_of_nhds
  intro y hy Z q hq
  have hD := HasFDerivAt.fun_sum (u := Finset.univ) (A := A)
    (fun i _ => ((hA i).differentiable (by simp) y).hasFDerivAt)
  rw [hD.fderiv, sum_apply]
  calc
    _ = ∑ i : s, p i y * (‖gradient q y‖ * g y) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hit : y ∈ tsupport (p i)
      · have hiy := hs i hit
        obtain ⟨hz, hval⟩ := he i.val y ⟨hy, hiy⟩
        have h1 := (hp i).differentiable (by simp) y
        have h2 := ((hf i.val).contDiffAt ((ho i.val).mem_nhds hiy)).differentiableAt (by simp)
        unfold A
        rw [product_deriv_zero h1 h2 hz, smul_apply, smul_eq_mul,
          hval Z q hq]
      · have hz : p i y = 0 := (notMem_tsupport_iff_eventuallyEq.mp hit).eq_of_nhds
        have hzero : A i =ᶠ[𝓝 y] fun _ => 0 := away_zero hit
        rw [hzero.fderiv_eq, fderiv_const_apply, hz, zero_mul]
        rfl
    _ = _ := by rw [← Finset.sum_mul, hone y hy, one_mul]

end Neumann
end

open Set Filter Topology OMA.S_mo_412149
open scoped ContDiff InnerProductSpace Manifold

noncomputable section
namespace Neumann
variable {Ω U V : Set Euclidean3} {x : Euclidean3} {ρ σ g u : Euclidean3 → ℝ}

open MeasureTheory Laplacian InnerProductSpace

lemma surface_eq (hd : IsSmoothBoundedDomain Ω) (hg : Continuous g) (hu : Continuous u)
    (he : ∀ p : smoothTests, (∫ y in frontier Ω, g y * p.val y ∂surfaceMeasure) =
      ∫ y in frontier Ω, u y * p.val y ∂surfaceMeasure) :
    EqOn g u (frontier Ω) := by
  have : IsFiniteMeasure (surfaceMeasure.restrict (frontier Ω)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact surface_finite hd⟩
  have ha : ∀ᵐ y ∂surfaceMeasure.restrict (frontier Ω), g y = u y := by
    apply ae_eq_of_integral_contDiff_smul_eq hg.locallyIntegrable hu.locallyIntegrable
    intro p hp _
    simpa only [smul_eq_mul, mul_comm] using he ⟨p, hp⟩
  intro y hy
  by_contra h
  have hn : {z | g z ≠ u z} ∈ 𝓝 y := (isClosed_eq hg hu).isOpen_compl.mem_nhds h
  have hzero := ae_iff.mp ha
  rw [Measure.restrict_apply' isClosed_frontier.measurableSet, inter_comm] at hzero
  exact (surface_positive hd hy hn).ne' hzero

lemma lap_cont (f : smoothTests) : Continuous (laplacian f.val) := by
  have hc : Continuous (iteratedFDeriv ℝ 2 f.val) :=
    (test_smooth f).continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞))))
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact continuous_finsetSum _ fun _ _ => hc.eval continuous_const

lemma tests_interior (hd : IsSmoothBoundedDomain Ω) (hu : Continuous u)
    (he : ∀ p : smoothTests, tsupport p.val ⊆ Ω → (∫ y in Ω, u y * p.val y) = 0) :
    ∀ y ∈ Ω, u y = 0 := by
  have ha : ∀ᵐ y ∂volume, y ∈ Ω → u y = 0 := by
    apply hd.1.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hu.continuousOn.locallyIntegrableOn hd.1.measurableSet)
    intro p hp _ hs
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)]
    · simpa only [smul_eq_mul, mul_comm] using he ⟨p, hp⟩ hs
    · intro z hz
      rw [image_eq_zero_of_notMem_tsupport (mt (@hs z) hz), zero_smul]
  have heq : u =ᵐ[volume.restrict Ω] fun _ => 0 := (ae_restrict_iff' hd.1.measurableSet).mpr ha
  exact fun _ hy => Measure.eqOn_open_of_ae_eq heq hd.1 hu.continuousOn continuousOn_const hy

def GreenFormula (hd : IsSmoothBoundedDomain Ω) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ f : smoothTests, ∃ N : Euclidean3 → ℝ,
    Continuous N ∧ NormalData Ω N f.val ∧ ∀ p : smoothTests,
      ⟪gradMap hd f, gradMap hd p⟫_ℝ =
        b * (∫ y in frontier Ω, N y * p.val y ∂surfaceMeasure) -
          (∫ y in Ω, laplacian f.val y * p.val y)

lemma test_boundary_zero (ho : IsOpen Ω) (p : smoothTests) (hs : tsupport p.val ⊆ Ω)
    (g : Euclidean3 → ℝ) : (∫ y in frontier Ω, g y * p.val y ∂surfaceMeasure) = 0 := by
  have hz : EqOn (fun y => g y * p.val y) (fun _ => 0) (frontier Ω) := by
    intro y hy
    rw [ho.frontier_eq] at hy
    exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (mt (@hs y) hy.2))
  rw [setIntegral_congr_fun isClosed_frontier.measurableSet hz, integral_zero]

lemma strong_of_weak (hd : IsSmoothBoundedDomain Ω) (hgreen : GreenFormula hd)
    (hg : Continuous g) (f : smoothTests) (hw : WeakGradient hd g (gradMap hd f)) :
    ∃ u : Euclidean3 → ℝ, ContDiff ℝ ∞ u ∧ (∀ y ∈ Ω, laplacian u y = 0) ∧ NormalData Ω g u := by
  obtain ⟨b, _, h⟩ := hgreen
  obtain ⟨N, hN, hn, hf⟩ := h f
  have hl : ∀ y ∈ Ω, laplacian f.val y = 0 := by
    apply tests_interior hd (lap_cont f)
    intro p hp
    have he := hf p
    rw [hw.2 p, test_boundary_zero hd.1 p hp, test_boundary_zero hd.1 p hp, mul_zero] at he
    exact (sub_eq_self.mp he.symm)
  have he : EqOn g (fun y => b * N y) (frontier Ω) := by
    apply surface_eq hd hg (continuous_const.mul hN)
    intro p
    have hz : (∫ y in Ω, laplacian f.val y * p.val y) = 0 := by
      have hzero : EqOn (fun y => laplacian f.val y * p.val y) (fun _ => 0) Ω :=
        fun y hy => mul_eq_zero_of_left (hl y hy) _
      rw [setIntegral_congr_fun hd.1.measurableSet hzero, integral_zero]
    rw [← hw.2 p, hf p, hz, sub_zero, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => (mul_assoc b (N y) (p.val y)).symm)
  refine ⟨b • f.val, contDiff_const.smul (test_smooth f), ?_, ?_⟩
  · intro y hy
    have h2 : ContDiffAt ℝ 2 f.val y := (test_smooth f).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞))))
    rw [laplacian_smul b h2, hl y hy, smul_zero]
  · intro y hy W q hq
    rw [fderiv_const_smul ((test_smooth f).differentiable (by simp) y), smul_apply,
      smul_eq_mul, hn y hy W q hq, he hy]
    exact mul_left_comm _ _ _

end Neumann
end

open Set Filter Topology OMA.S_mo_412149
open scoped ContDiff InnerProductSpace Manifold

noncomputable section
namespace Neumann
variable {Ω U V : Set Euclidean3} {x : Euclidean3} {ρ σ g u : Euclidean3 → ℝ}

open MeasureTheory

def HalfSpaceExtension : Prop :=
  ∀ (D : Euclidean3 →L[ℝ] ℝ), Function.Surjective D →
    ∀ r : ℝ, 0 < r → ∀ f : Euclidean3 → ℝ,
      ContDiffOn ℝ ∞ f (Metric.ball 0 r ∩ D ⁻¹' Iic 0) →
        ∃ W F, IsOpen W ∧ 0 ∈ W ∧ ContDiffOn ℝ ∞ F W ∧
          EqOn f F ((Metric.ball 0 r ∩ D ⁻¹' Iic 0) ∩ W)

def SmoothToBoundary (Ω : Set Euclidean3) (f : Euclidean3 → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f Ω ∧ ∀ y ∈ frontier Ω, ∃ c : FlatChart Ω y,
    ContDiffOn ℝ ∞ (f ∘ c.e.symm) (c.e.target ∩ c.D ⁻¹' Iic 0)

lemma extend_closure (hd : IsSmoothBoundedDomain Ω) (hs : HalfSpaceExtension)
    (hu : SmoothToBoundary Ω u) :
    ∃ F, ContDiff ℝ ∞ F ∧ EqOn u F (closure Ω) := by
  apply patch_values (compact_closure hd)
  intro y hy
  by_cases hi : y ∈ Ω
  · exact ⟨Ω, u, hd.1, hi, hu.1, fun _ _ => rfl⟩
  have hb : y ∈ frontier Ω := by rw [hd.1.frontier_eq]; exact ⟨hy, hi⟩
  obtain ⟨c, hc⟩ := hu.2 y hb
  rw [c.target] at hc
  obtain ⟨T, F, ho, h0, hF, he⟩ := hs c.D c.onto c.r c.positive _ hc
  refine ⟨c.e.source ∩ c.e ⁻¹' T, F ∘ c.e, c.e.isOpen_inter_preimage ho,
    ⟨c.source, show c.e y ∈ T by rw [c.center]; exact h0⟩,
    hF.comp (c.smooth.mono inter_subset_left) (fun _ h => h.2), ?_⟩
  rintro z ⟨hz, hzS, hzT⟩
  have hball := c.e.map_source hzS
  rw [c.target] at hball
  have heq := he (show c.e z ∈ (Metric.ball 0 c.r ∩ c.D ⁻¹' Iic 0) ∩ T from
    ⟨⟨hball, (c.closedSide hzS).mpr hz⟩, hzT⟩)
  simpa only [Function.comp_apply, c.e.left_inv hzS] using heq

def WeakRegularity (hd : IsSmoothBoundedDomain Ω) : Prop :=
  ∀ G : Euclidean3 → ℝ, ContDiff ℝ ∞ G →
    ∀ w : FieldSpace Ω, WeakGradient hd G w →
      ∃ f, SmoothToBoundary Ω f ∧ gradient f =ᵐ[volume.restrict Ω] w

lemma realize (hd : IsSmoothBoundedDomain Ω) (hs : HalfSpaceExtension)
    (hr : WeakRegularity hd) (hg : ContDiff ℝ ∞ g)
    {w : FieldSpace Ω} (hw : WeakGradient hd g w) :
    ∃ p : smoothTests, gradMap hd p = w := by
  obtain ⟨f, hf, he⟩ := hr g hg w hw
  obtain ⟨F, hF, heq⟩ := extend_closure hd hs hf
  let p : smoothTests := ⟨F, hF⟩
  refine ⟨p, Lp.ext ((gradient_mem hd p).coeFn_toLp.trans (EventuallyEq.trans ?_ he))⟩
  filter_upwards [ae_restrict_mem hd.1.measurableSet] with y hy
  have h : f =ᶠ[𝓝 y] F := heq.eventuallyEq_of_mem (mem_of_superset (hd.1.mem_nhds hy) subset_closure)
  change gradient F y = gradient f y
  rw [gradient, gradient, h.fderiv_eq]

end Neumann
end

open Set Filter Topology OMA.S_mo_412149
open scoped ContDiff InnerProductSpace Manifold

noncomputable section
namespace Neumann
variable {Ω U V : Set Euclidean3} {x : Euclidean3} {ρ σ g u : Euclidean3 → ℝ}

open MeasureTheory Laplacian InnerProductSpace

def Solvable (Ω : Set Euclidean3) (g : Euclidean3 → ℝ) : Prop :=
  ∃ (f : Euclidean3 → ℝ) (W : Set Euclidean3),
    IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ ∞ f W ∧
      (∀ y ∈ Ω, laplacian f y = 0) ∧ NormalData Ω g f

lemma solve_linear (hd : IsSmoothBoundedDomain Ω) (L : Euclidean3 →L[ℝ] ℝ)
    (h : ∀ y ∈ frontier Ω, ∃ W r, LocalDefiningFunction Ω y W r ∧
      L (NormedSpace.normalize (gradient r y)) = g y) : Solvable Ω g := by
  refine ⟨L, univ, isOpen_univ, subset_univ _, L.contDiff.contDiffOn, ?_,
    (normalData_iff hd).mpr ?_⟩
  · intro y _
    have hD : fderiv ℝ L = fun _ => L := funext fun _ => L.fderiv
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp [iteratedFDeriv_two_apply, hD]
  · simpa only [L.fderiv] using h

lemma solve_zero (h : ∀ y ∈ frontier Ω, g y = 0) : Solvable Ω g := by
  refine ⟨fun _ => 0, univ, isOpen_univ, subset_univ _, contDiffOn_const, ?_, ?_⟩
  · intro y _
    simp
  · intro y hy W r _
    simp [h y hy]

lemma solve_from_weak (hd : IsSmoothBoundedDomain Ω) (hg : SmoothBoundaryData Ω g)
    (hz : (∫ y in frontier Ω, g y ∂surfaceMeasure) = 0)
    (ht : TraceBound hd) (hr : WeakRegularity hd) (hs : HalfSpaceExtension)
    (hgreen : GreenFormula hd) : Solvable Ω g := by
  obtain ⟨G, hG, he⟩ := extend_data hd hg
  rw [setIntegral_congr_fun isClosed_frontier.measurableSet he] at hz
  obtain ⟨w, hw⟩ := solve_weak hd ht hG.continuous hz
  obtain ⟨f, hf⟩ := realize hd hs hr hG hw
  rw [← hf] at hw
  obtain ⟨F, hF, hl, hn⟩ := strong_of_weak hd hgreen hG.continuous f hw
  refine ⟨F, univ, isOpen_univ, subset_univ _, hF.contDiffOn, hl, ?_⟩
  intro y hy W r h
  rw [he hy]
  exact hn y hy W r h

theorem reduction (hs : HalfSpaceExtension)
    (hb : ∀ Ω : Set Euclidean3, ∀ hd : IsSmoothBoundedDomain Ω,
      TraceBound hd ∧ WeakRegularity hd ∧ GreenFormula hd) :
    type_of% @OMA.S_mo_412149.main := by
  intro A hd G h
  obtain ⟨ht, hr, hgreen⟩ := hb A hd
  exact solve_from_weak hd h.1 h.2.2 ht hr hs hgreen

def Correction (Ω : Set Euclidean3) (f : Euclidean3 → ℝ) : Prop :=
  ∃ (v : Euclidean3 → ℝ) (W : Set Euclidean3),
    IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ ∞ v W ∧
      (∀ y ∈ Ω, laplacian v y = -laplacian f y) ∧ NormalData Ω (fun _ => 0) v

lemma smooth_two {f : Euclidean3 → ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ 2 f x :=
  hf.of_le (WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞))))

lemma correction_iff {f : Euclidean3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hn : NormalData Ω g f) : Correction Ω f ↔ Solvable Ω g := by
  constructor
  · rintro ⟨v, W, ho, hw, hv, hl, h0⟩
    refine ⟨v + f, W, ho, hw, hv.add hf.contDiffOn, ?_, ?_⟩
    · intro y hy
      have hv2 := smooth_two (hv.contDiffAt (ho.mem_nhds (hw (subset_closure hy))))
      rw [hv2.laplacian_add (smooth_two hf.contDiffAt), hl y hy, neg_add_cancel]
    · intro y hy Z r hr
      have hv1 := (hv.contDiffAt (ho.mem_nhds (hw (frontier_subset_closure hy)))).differentiableAt
        (by simp)
      have hf1 := hf.differentiable (by simp) y
      rw [(hv1.hasFDerivAt.add hf1.hasFDerivAt).fderiv, add_apply, h0 y hy Z r hr, mul_zero,
        zero_add, hn y hy Z r hr]
  · rintro ⟨v, W, ho, hw, hv, hl, h0⟩
    refine ⟨v - f, W, ho, hw, hv.sub hf.contDiffOn, ?_, ?_⟩
    · intro y hy
      have hv2 := smooth_two (hv.contDiffAt (ho.mem_nhds (hw (subset_closure hy))))
      rw [hv2.laplacian_sub (smooth_two hf.contDiffAt), hl y hy, zero_sub]
    · intro y hy Z r hr
      have hv1 := (hv.contDiffAt (ho.mem_nhds (hw (frontier_subset_closure hy)))).differentiableAt
        (by simp)
      have hf1 := hf.differentiable (by simp) y
      rw [(hv1.hasFDerivAt.sub hf1.hasFDerivAt).fderiv, sub_apply, h0 y hy Z r hr, hn y hy Z r hr,
        sub_self, mul_zero]

theorem poisson_reduction
    (hp : ∀ A : Set Euclidean3, IsSmoothBoundedDomain A →
      ∀ G F : Euclidean3 → ℝ, ContDiff ℝ ∞ F → (∀ y ∈ frontier A, F y = 0) →
        NormalData A G F → IntegrableOn G (frontier A) surfaceMeasure →
          (∫ y in frontier A, G y ∂surfaceMeasure) = 0 → Correction A F) :
    type_of% @OMA.S_mo_412149.main := by
  intro A hd G h
  obtain ⟨F, hF, h0, hn⟩ := smooth_lift hd h.1
  exact (correction_iff hF hn).mp (hp A hd G F hF h0 hn h.2.1 h.2.2)

end Neumann
end

open Set Filter Topology OMA.S_mo_412149
open scoped ContDiff InnerProductSpace Manifold

noncomputable section
namespace Neumann
variable {Ω U V : Set Euclidean3} {x : Euclidean3} {ρ σ g u : Euclidean3 → ℝ}

open MeasureTheory Laplacian

/-- The center can depend on the test function. Only the constant must be uniform. -/
def PoincareBound (hd : IsSmoothBoundedDomain Ω) : Prop :=
  ∃ C : ℝ, ∀ p : smoothTests, ∃ a : ℝ, (∫ y in Ω, ‖p.val y - a‖) ≤ C * ‖gradMap hd p‖

def centered (p : smoothTests) (a : ℝ) : smoothTests :=
  ⟨fun y => p.val y - a, (test_smooth p).sub contDiff_const⟩

lemma centered_gradient (hd : IsSmoothBoundedDomain Ω) (p : smoothTests) (a : ℝ) :
    gradMap hd (centered p a) = gradMap hd p := by
  refine MemLp.toLp_congr (gradient_mem hd (centered p a)) (gradient_mem hd p) ?_
  apply Eventually.of_forall
  intro y
  change gradient (fun z => p.val z - a) y = gradient p.val y
  rw [gradient, gradient, fderiv_sub_const]

lemma centered_load (hd : IsSmoothBoundedDomain Ω)
    (hi : IntegrableOn g (frontier Ω) surfaceMeasure)
    (hz : (∫ y in frontier Ω, g y ∂surfaceMeasure) = 0) (p : smoothTests) (a : ℝ) :
    (∫ y in frontier Ω, g y * (centered p a).val y ∂surfaceMeasure) =
      ∫ y in frontier Ω, g y * p.val y ∂surfaceMeasure := by
  change (∫ y in frontier Ω, g y * (p.val y - a) ∂surfaceMeasure) = _
  simp_rw [mul_sub]
  rw [integral_sub (f := fun y => g y * p.val y) (g := fun y => g y * a)
    (hi.mul_continuousOn (test_smooth p).continuous.continuousOn (compact_boundary hd))
    (hi.mul_const a), integral_mul_const, hz, zero_mul, sub_zero]

lemma data_unique (hd : IsSmoothBoundedDomain Ω) {k : Euclidean3 → ℝ}
    (hg : NormalData Ω g u) (hk : NormalData Ω k u) : EqOn g k (frontier Ω) := by
  intro y hy
  obtain ⟨W, r, hr⟩ := hd.2.2.2 y hy
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hr.2.2.2.2.1)
    ((hg y hy W r hr).symm.trans (hk y hy W r hr))

/-- Integration by parts against the lift moves the load to the interior.
The zero flux allows an arbitrary constant to be subtracted from the test function. -/
lemma load_identity (hd : IsSmoothBoundedDomain Ω) (hgr : GreenFormula hd)
    (hg : SmoothBoundaryData Ω g) (hi : IntegrableOn g (frontier Ω) surfaceMeasure)
    (hz : (∫ y in frontier Ω, g y ∂surfaceMeasure) = 0) :
    ∃ b : ℝ, 0 < b ∧ ∃ f : smoothTests, ∀ (p : smoothTests) (a : ℝ),
      b * (∫ y in frontier Ω, g y * p.val y ∂surfaceMeasure) =
        ⟪gradMap hd f, gradMap hd p⟫_ℝ + ∫ y in Ω, laplacian f.val y * (p.val y - a) := by
  obtain ⟨F, hF, _, hn⟩ := smooth_lift hd hg
  let f : smoothTests := ⟨F, hF⟩
  obtain ⟨b, hb, h⟩ := hgr
  obtain ⟨N, _, hN, he⟩ := h f
  have heq := data_unique hd hN hn
  refine ⟨b, hb, f, fun p a => ?_⟩
  have he' := he (centered p a)
  have hsub : EqOn (fun y => N y * (centered p a).val y)
      (fun y => g y * (centered p a).val y) (frontier Ω) :=
    fun _ hy => congrArg (· * _) (heq hy)
  rw [centered_gradient hd, setIntegral_congr_fun isClosed_frontier.measurableSet hsub,
    centered_load hd hi hz] at he'
  exact (eq_sub_iff_add_eq.mp he').symm

lemma lap_bound (hd : IsSmoothBoundedDomain Ω) (f : smoothTests) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (p : smoothTests) (a : ℝ),
      ‖∫ y in Ω, laplacian f.val y * (p.val y - a)‖ ≤ M * ∫ y in Ω, ‖p.val y - a‖ := by
  obtain ⟨M, hM⟩ := (compact_closure hd).exists_bound_of_continuousOn
    (lap_cont f).continuousOn
  refine ⟨|M|, abs_nonneg M, fun p a => ?_⟩
  rw [← integral_const_mul]
  have hc : Continuous (fun y => |M| * ‖p.val y - a‖) :=
    continuous_const.mul ((test_smooth p).continuous.sub continuous_const).norm
  have hi := hc.continuousOn.integrableOn_of_subset_isCompact (μ := volume) (compact_closure hd)
    hd.1.measurableSet subset_closure hd.2.2.1.measure_lt_top.ne
  apply norm_integral_le_of_norm_le hi
  filter_upwards [ae_restrict_mem hd.1.measurableSet] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((hM y (subset_closure hy)).trans (le_abs_self M)) (norm_nonneg _)

lemma weak_of_poincare (hd : IsSmoothBoundedDomain Ω) (hp : PoincareBound hd)
    (hgr : GreenFormula hd) (hg : SmoothBoundaryData Ω g)
    (hi : IntegrableOn g (frontier Ω) surfaceMeasure)
    (hz : (∫ y in frontier Ω, g y ∂surfaceMeasure) = 0) :
    ∃ w, WeakGradient hd g w := by
  obtain ⟨b, hb, f, he⟩ := load_identity hd hgr hg hi hz
  obtain ⟨M, hm, hM⟩ := lap_bound hd f
  obtain ⟨C, hC⟩ := hp
  apply weak_exists hd hi
  refine ⟨(‖gradMap hd f‖ + M * C) / b, fun p => ?_⟩
  obtain ⟨a, ha⟩ := hC p
  rw [div_mul_eq_mul_div, le_div_iff₀ hb, mul_comm _ b, ← Real.norm_of_nonneg hb.le,
    ← norm_mul, he p a, add_mul, mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _)
    ((hM p a).trans (mul_le_mul_of_nonneg_left ha hm)))

theorem reduction_poincare (hs : HalfSpaceExtension)
    (hb : ∀ Ω : Set Euclidean3, ∀ hd : IsSmoothBoundedDomain Ω,
      PoincareBound hd ∧ WeakRegularity hd ∧ GreenFormula hd) :
    type_of% @OMA.S_mo_412149.main := by
  intro A hd g h
  obtain ⟨hp, hr, hgreen⟩ := hb A hd
  obtain ⟨G, hG, he⟩ := extend_data hd h.1
  have hz := h.2.2
  rw [setIntegral_congr_fun isClosed_frontier.measurableSet he] at hz
  have hdata : SmoothBoundaryData A G :=
    fun y _ => ⟨univ, G, isOpen_univ, mem_univ y, hG.contDiffOn, fun _ _ => rfl⟩
  obtain ⟨w, hw⟩ := weak_of_poincare hd hp hgreen hdata (boundary_integrable hd hG.continuous) hz
  obtain ⟨f, hf⟩ := realize hd hs hr hG hw
  rw [← hf] at hw
  obtain ⟨F, hF, hl, hn⟩ := strong_of_weak hd hgreen hG.continuous f hw
  refine ⟨F, univ, isOpen_univ, subset_univ _, hF.contDiffOn, hl, ?_⟩
  intro y hy W r h
  rw [he hy]
  exact hn y hy W r h

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x : Euclidean3}

lemma int_bounded {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {s : Set E} {f : E → ℝ} (hf : Continuous f) (hs : Bornology.IsBounded s) :
    IntegrableOn f s μ :=
  (hf.continuousOn.integrableOn_compact hs.isCompact_closure).mono_set subset_closure

lemma grad_cont (p : smoothTests) : Continuous (gradient p.val) :=
  continuousOn_univ.mp (smooth_gradient isOpen_univ (test_smooth p).contDiffOn).continuousOn

def variation (Ω : Set Euclidean3) (p : smoothTests) : ℝ :=
  ∫ x in Ω, ‖gradient p.val x‖

lemma move_point (p : smoothTests) (y h : Euclidean3) :
    ‖p.val (y + h) - p.val y‖ ≤
      ∫ t in Ioc (0 : ℝ) 1, ‖gradient p.val (y + t • h)‖ * ‖h‖ := by
  let f := fun t : ℝ => y + t • h
  have hf : Continuous f := by unfold f; fun_prop
  have hd (t : ℝ) : HasDerivAt (p.val ∘ f) ⟪gradient p.val (f t), h⟫_ℝ t := by
    rw [inner_gradient_left]
    apply ((test_smooth p).differentiable (by simp) (f t)).hasFDerivAt.comp_hasDerivAt
    simpa [f] using ((hasDerivAt_id' t).smul_const h).const_add y
  have hi : Continuous (fun t => ⟪gradient p.val (f t), h⟫_ℝ) :=
    ((grad_cont p).comp hf).inner continuous_const
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => hd t) (hi.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one] at he
  simp only [Function.comp_apply, f, one_smul, zero_smul, add_zero] at he
  rw [← he]
  exact norm_integral_le_of_norm_le
    (int_bounded (((grad_cont p).comp hf).norm.mul continuous_const) (isBounded_Ioc _ _))
    (Eventually.of_forall fun _ => norm_inner_le_norm _ _)

lemma shift_norm {f : Euclidean3 → ℝ} (hi : IntegrableOn f V)
    (hn : ∀ y, 0 ≤ f y) (h : Euclidean3) (hs : ∀ y ∈ U, y + h ∈ V) :
    (∫ y in U, f (y + h)) ≤ ∫ y in V, f y := by
  have hm := measurePreserving_add_right (volume : Measure Euclidean3) h
  have he := (Homeomorph.addRight h).measurableEmbedding
  rw [← hm.setIntegral_preimage_emb he f V]
  exact setIntegral_mono_set ((hm.integrableOn_comp_preimage he).mpr hi)
    (Eventually.of_forall fun _ => hn _) (Eventually.of_forall fun _ hy => hs _ hy)

lemma move_bound (hd : IsSmoothBoundedDomain Ω) (p : smoothTests) (h : Euclidean3)
    (hs : ∀ y ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, y + t • h ∈ Ω) :
    (∫ y in U, ‖p.val (y + h) - p.val y‖) ≤ variation Ω p * ‖h‖ := by
  have hb := hd.2.2.1.subset (show U ⊆ Ω from fun y hy => by
    simpa using hs y hy 0 (left_mem_Icc.mpr zero_le_one))
  let F := fun (y : Euclidean3) (t : ℝ) => ‖gradient p.val (y + t • h)‖ * ‖h‖
  have hc : Continuous (Function.uncurry F) :=
    ((grad_cont p).comp (show Continuous (fun z : Euclidean3 × ℝ => z.1 + z.2 • h)
      by fun_prop)).norm.mul continuous_const
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict U).prod (volume.restrict (Ioc 0 1))) := by
    rw [Measure.prod_restrict]
    exact int_bounded hc (hb.prod (isBounded_Ioc _ _))
  have hp := (test_smooth p).continuous
  refine (integral_mono (int_bounded ((hp.comp (continuous_id.add continuous_const)).sub
    hp).norm hb) hi.integral_prod_left (move_point p · h)).trans ?_
  refine (integral_integral_swap hi).le.trans ?_
  have hc' := int_bounded (μ := volume) (continuous_const
    (y := variation Ω p * ‖h‖)) (isBounded_Ioc (0 : ℝ) 1)
  refine (setIntegral_mono_on hi.integral_prod_right hc' measurableSet_Ioc ?_).trans ?_
  · intro t ht
    simp only [Function.uncurry, F]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (shift_norm
      (int_bounded (grad_cont p).norm hd.2.2.1) (fun _ => norm_nonneg _) (t • h)
      (fun y hy => hs y hy t ⟨ht.1.le, ht.2⟩)) (norm_nonneg _)
  · simp [Real.volume_real_Ioc]

lemma variation_bound (hd : IsSmoothBoundedDomain Ω) :
    ∃ C : ℝ, ∀ p : smoothTests, variation Ω p ≤ C * ‖gradMap hd p‖ := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hd.2.2.1.measure_lt_top⟩
  have ho := memLp_const (p := 2) (μ := volume.restrict Ω) (1 : ℝ)
  refine ⟨‖ho.toLp _‖, fun p => ?_⟩
  have hn := (gradient_mem hd p).norm
  have he : variation Ω p = ⟪ho.toLp _, hn.toLp _⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ho.coeFn_toLp, hn.coeFn_toLp] with y hy hz
    rw [hy, hz, Real.inner_apply, one_mul]
  have hnorm : ‖hn.toLp _‖ = ‖gradMap hd p‖ := by
    change _ = ‖(gradient_mem hd p).toLp _‖
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm]
  rw [he, ← hnorm]
  exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact norm_inner_le_norm _ _)

def Controlled (Ω U : Set Euclidean3) (a : smoothTests → ℝ) : Prop :=
  ∃ C : ℝ, ∀ p : smoothTests, (∫ y in U, ‖p.val y - a p‖) ≤ C * variation Ω p

lemma local_center (hd : IsSmoothBoundedDomain Ω) {r : ℝ}
    (hr : 0 < r) (hs : ball x (3 * r) ⊆ Ω) :
    ∃ a, Controlled Ω (ball x r) a := by
  let B := ball x r
  let H := ball (0 : Euclidean3) (2 * r)
  let m := volume.real B
  have hm : 0 < m := ENNReal.toReal_pos
    (isOpen_ball.measure_pos (μ := volume) (nonempty_ball.mpr hr : B.Nonempty)).ne' isBounded_ball.measure_lt_top.ne
  let a := fun p : smoothTests => (∫ y in B, p.val y) / m
  refine ⟨a, (∫ h in H, ‖h‖) / m, fun p => ?_⟩
  let F := fun y h => ‖p.val (y + h) - p.val y‖
  have hp := (test_smooth p).continuous
  have hc : Continuous (Function.uncurry F) :=
    ((hp.comp (continuous_fst.add continuous_snd)).sub (hp.comp continuous_fst)).norm
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict B).prod (volume.restrict H)) := by
    rw [Measure.prod_restrict]
    exact int_bounded hc (isBounded_ball.prod isBounded_ball)
  rw [div_mul_eq_mul_div, le_div_iff₀ hm, ← integral_mul_const]
  refine (setIntegral_mono_on (int_bounded ((hp.sub continuous_const).norm.mul
    continuous_const) isBounded_ball) hi.integral_prod_left measurableSet_ball ?_).trans ?_
  · intro y hy
    have he : (∫ z in B, p.val z - p.val y) = (a p - p.val y) * m := by
      rw [integral_sub (int_bounded hp isBounded_ball)
        (int_bounded continuous_const isBounded_ball), setIntegral_const, smul_eq_mul,
        sub_mul, show a p * m = _ from div_mul_cancel₀ _ hm.ne', mul_comm (p.val y)]
    change ‖p.val y - a p‖ * m ≤ ∫ h in H, F y h
    rw [norm_sub_rev]
    have hmul : ‖(a p - p.val y) * m‖ = ‖a p - p.val y‖ * m := by
      rw [norm_mul, Real.norm_of_nonneg hm.le]
    rw [← hmul, ← he]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← (measurePreserving_add_left volume y).setIntegral_preimage_emb
      (Homeomorph.addLeft y).measurableEmbedding (fun z => ‖p.val z - p.val y‖) B]
    apply setIntegral_mono_set (int_bounded ((hp.comp (continuous_const.add
      continuous_id)).sub continuous_const).norm isBounded_ball) (Eventually.of_forall
      fun _ => norm_nonneg _)
    refine Eventually.of_forall fun h hh => ?_
    have h1 := mem_ball.mp (show y + h ∈ ball x r from hh)
    have h2 := mem_ball.mp hy
    have h3 := dist_triangle_right (y + h) y x
    rw [add_comm y, dist_add_self_left] at h3
    change h ∈ ball (0 : Euclidean3) (2 * r)
    rw [mem_ball, dist_zero_right]
    rw [add_comm y] at h1
    linarith
  · refine (integral_integral_swap hi).le.trans ?_
    rw [← integral_mul_const]
    apply setIntegral_mono_on hi.integral_prod_right
      (int_bounded (continuous_id.norm.mul continuous_const) isBounded_ball) measurableSet_ball
    intro h hh
    rw [mul_comm]
    apply move_bound hd p h
    intro y hy t ht
    apply hs
    have hh' := mem_ball.mp hh
    rw [dist_zero_right] at hh'
    refine mem_ball.mpr ((dist_triangle (y + t • h) y x).trans_lt ?_)
    rw [add_comm y, dist_add_self_left, norm_smul, Real.norm_of_nonneg ht.1]
    have hh'' := mul_le_of_le_one_left (norm_nonneg h) ht.2
    linarith [mem_ball.mp hy]

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x : Euclidean3}

def GoodAt (Ω : Set Euclidean3) (a : smoothTests → ℝ) (x : Euclidean3) : Prop :=
  ∃ U, IsOpen U ∧ x ∈ U ∧ Controlled Ω (Ω ∩ U) a

variable {a : smoothTests → ℝ}

lemma transport_good (hd : IsSmoothBoundedDomain Ω) (h : Euclidean3)
    (ho : IsOpen U) (hx : x ∈ U)
    (hs : ∀ y ∈ Ω ∩ U, ∀ t ∈ Icc (0 : ℝ) 1, y + t • h ∈ Ω)
    (hg : GoodAt Ω a (x + h)) : GoodAt Ω a x := by
  obtain ⟨V, hv, hy, C, hC⟩ := hg
  let W := U ∩ (fun z => z + h) ⁻¹' V
  refine ⟨W, ho.inter (hv.preimage (continuous_id.add continuous_const)), ⟨hx, hy⟩,
    ‖h‖ + C, fun p => ?_⟩
  have hseg : ∀ y ∈ Ω ∩ W, ∀ t ∈ Icc (0 : ℝ) 1, y + t • h ∈ Ω :=
    fun y h' => hs y ⟨h'.1, h'.2.1⟩
  have hp := (test_smooth p).continuous
  have ht : Continuous (fun y => p.val (y + h)) := hp.comp (continuous_id.add continuous_const)
  have hb := hd.2.2.1.subset (show Ω ∩ W ⊆ Ω from inter_subset_left)
  have h1 := int_bounded (μ := volume) (ht.sub hp).norm hb
  have h2 := int_bounded (μ := volume) (ht.sub (continuous_const (y := a p))).norm hb
  refine (integral_mono (int_bounded (hp.sub continuous_const).norm hb) (h1.add h2)
    (fun y => ?_)).trans ?_
  · change ‖p.val y - a p‖ ≤ ‖p.val (y + h) - p.val y‖ + ‖p.val (y + h) - a p‖
    rw [norm_sub_rev (p.val (y + h)) (p.val y)]
    simpa only [dist_eq_norm] using dist_triangle (p.val y) (p.val (y + h)) (a p)
  rw [integral_add' h1 h2, add_mul, mul_comm ‖h‖]
  refine add_le_add (move_bound hd p h hseg) (le_trans ?_ (hC p))
  apply shift_norm (int_bounded (hp.sub continuous_const).norm
    (hd.2.2.1.subset inter_subset_left)) (fun _ => norm_nonneg _)
  exact fun y hy => ⟨by simpa using hseg y hy 1 (right_mem_Icc.mpr zero_le_one), hy.2.2⟩

lemma good_in_ball (hd : IsSmoothBoundedDomain Ω) {y z : Euclidean3} {r : ℝ}
    (hs : ball z r ⊆ Ω) (hx : x ∈ ball z r) (hy : y ∈ ball z r)
    (hg : GoodAt Ω a y) : GoodAt Ω a x := by
  let W := ball z r ∩ (fun w => w + (y - x)) ⁻¹' ball z r
  have hw : IsOpen W := isOpen_ball.inter (isOpen_ball.preimage
    (continuous_id.add continuous_const))
  apply transport_good hd (y - x) hw ⟨hx, show x + (y - x) ∈ ball z r by simpa using hy⟩
  · intro w h t ht
    apply hs
    have h' := (convex_ball z r).segment_subset h.2.1
      (show w + (y - x) ∈ ball z r from h.2.2)
    rw [segment_eq_image', add_sub_cancel_left] at h'
    exact h' (mem_image_of_mem _ ht)
  · simpa using hg

lemma good_interior (hd : IsSmoothBoundedDomain Ω) :
    ∃ a, ∀ x ∈ Ω, GoodAt Ω a x := by
  obtain ⟨x, hx⟩ := hd.2.1.1
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp hd.1 x hx
  obtain ⟨a, ha⟩ := local_center (x := x) (r := r / 3) hd (by positivity)
    (by rw [show 3 * (r / 3) = r by ring]; exact hs)
  have hsub := (ball_subset_ball (show r / 3 ≤ r by linarith)).trans hs
  have hx' : GoodAt Ω a x :=
    ⟨ball x (r / 3), isOpen_ball, mem_ball_self (by positivity),
      by rw [inter_eq_self_of_subset_right hsub]; exact ha⟩
  refine ⟨a, fun y hy => ?_⟩
  refine (hd.2.1.2.induction₂ (fun z w => GoodAt Ω a z ↔ GoodAt Ω a w) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hy).mp hx'
  intro z hz
  obtain ⟨s, hs', hz'⟩ := Metric.isOpen_iff.mp hd.1 z hz
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hs')] with w hw
  exact ⟨good_in_ball hd hz' hw (mem_ball_self hs'),
    good_in_ball hd hz' (mem_ball_self hs') hw⟩

lemma good_boundary (hd : IsSmoothBoundedDomain Ω) (ha : ∀ z ∈ Ω, GoodAt Ω a z)
    (hx : x ∈ frontier Ω) : GoodAt Ω a x := by
  obtain ⟨V, f, hf⟩ := hd.2.2.2 x hx
  let v := -gradient f x
  have hn : fderiv ℝ f x v < 0 := by
    rw [← inner_gradient_left, show v = -gradient f x from rfl, inner_neg_right, real_inner_self_eq_norm_sq]
    exact neg_neg_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hf.2.2.2.2.1))
  have hc := (hf.2.2.1.continuousOn_fderiv_of_isOpen hf.1 (by simp)).continuousAt
    (hf.1.mem_nhds hf.2.1)
  have he : ∀ᶠ y in 𝓝 x, fderiv ℝ f y v < 0 :=
    (hc.clm_apply continuousAt_const).eventually (gt_mem_nhds hn)
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (hf.1.mem_nhds hf.2.1) he)
  have hl : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    have h : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa using (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have ht0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hb⟩ := (ht0.and (hl.eventually
    (eventually_mem_set.mpr (ball_mem_nhds x hr)))).exists
  let h := δ • v
  let W := ball x r ∩ (fun z => z + h) ⁻¹' ball x r
  have hw : IsOpen W := isOpen_ball.inter (isOpen_ball.preimage
    (continuous_id.add continuous_const))
  have hW : x ∈ W := ⟨mem_ball_self hr, hb⟩
  have drop (y : Euclidean3) (hy : y ∈ W) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      y + t • h ∈ V ∧ f (y + t • h) < f y := by
    let l := fun s : ℝ => y + s • h
    have hseg := (convex_ball x r).segment_subset hy.1
      (show y + h ∈ ball x r from hy.2)
    rw [segment_eq_image', add_sub_cancel_left] at hseg
    have hm (s : ℝ) (hs' : s ∈ Icc (0 : ℝ) 1) : l s ∈ V ∧ fderiv ℝ f (l s) v < 0 :=
      hs (hseg (mem_image_of_mem _ hs'))
    have hder (s : ℝ) (hs' : s ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (f ∘ l) (fderiv ℝ f (l s) h) s := by
      have hd' := (hf.2.2.1.contDiffAt (hf.1.mem_nhds (hm s hs').1)).differentiableAt (by simp)
      apply hd'.hasFDerivAt.comp_hasDerivAt
      simpa [l] using ((hasDerivAt_id' s).smul_const h).const_add y
    have hd' : StrictAntiOn (f ∘ l) (Icc (0 : ℝ) 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun s h' => (hder s h').continuousAt.continuousWithinAt)
      intro s h'
      rw [(hder s (interior_subset h')).deriv, show h = δ • v from rfl, map_smul, smul_eq_mul]
      exact mul_neg_of_pos_of_neg hδ (hm s (interior_subset h')).2
    refine ⟨(hm t ⟨ht.1.le, ht.2⟩).1, ?_⟩
    simpa [l] using hd' (left_mem_Icc.mpr zero_le_one) ⟨ht.1.le, ht.2⟩ ht.1
  apply transport_good hd h hw hW
  · intro y hy t ht
    rcases ht.1.eq_or_lt with ht' | ht'
    · simpa [← ht'] using hy.1
    obtain ⟨hV, hlt⟩ := drop y hy.2 t ⟨ht', ht.2⟩
    exact (domain_iff hf hV).mpr (hlt.trans ((domain_iff hf (hs hy.2.1).1).mp hy.1))
  · obtain ⟨hV, hlt⟩ := drop x hW 1 ⟨zero_lt_one, le_rfl⟩
    rw [one_smul] at hV hlt
    exact ha _ ((domain_iff hf hV).mpr (hlt.trans_eq hf.2.2.2.1))

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x : Euclidean3}

lemma control_global (hd : IsSmoothBoundedDomain Ω) {a : smoothTests → ℝ}
    (ha : ∀ x ∈ closure Ω, GoodAt Ω a x) : Controlled Ω Ω a := by
  classical
  choose W ho hx hc using fun i : closure Ω => ha i.val i.property
  have hs : closure Ω ⊆ ⋃ i, W i := fun y hy =>
    mem_iUnion.mpr ⟨⟨y, hy⟩, hx ⟨y, hy⟩⟩
  obtain ⟨s, hcov⟩ := (compact_closure hd).elim_finite_subcover W ho hs
  choose C hC using hc
  refine ⟨∑ i ∈ s, C i, fun p => ?_⟩
  let f := fun y => ‖p.val y - a p‖
  have hi : IntegrableOn f Ω :=
    int_bounded ((test_smooth p).continuous.sub continuous_const).norm hd.2.2.1
  have hI (i) (_ : i ∈ s) := hi.indicator (ho i).measurableSet
  refine (setIntegral_mono_on hi (integrable_finsetSum _ hI) hd.1.measurableSet ?_).trans ?_
  · intro y hy
    obtain ⟨i, his, hiw⟩ := mem_iUnion₂.mp (hcov (subset_closure hy))
    have hn : ∀ j ∈ s, 0 ≤ (W j).indicator f y :=
      fun _ _ => indicator_nonneg (fun _ _ => norm_nonneg _) _
    exact (indicator_of_mem hiw f).symm.le.trans (Finset.single_le_sum hn his)
  rw [integral_finsetSum _ hI, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [setIntegral_indicator (ho i).measurableSet]
  exact hC i p

theorem poincare (hd : IsSmoothBoundedDomain Ω) : PoincareBound hd := by
  obtain ⟨a, ha⟩ := good_interior hd
  have hg : ∀ y ∈ closure Ω, GoodAt Ω a y := by
    intro y hy
    by_cases h : y ∈ Ω
    · exact ha y h
    · exact good_boundary hd ha (by rw [hd.1.frontier_eq]; exact ⟨hy, h⟩)
  obtain ⟨C, hC⟩ := control_global hd hg
  obtain ⟨M, hM⟩ := variation_bound hd
  refine ⟨|C| * M, fun p => ⟨a p, (hC p).trans ?_⟩⟩
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self _) (hM p) (integral_nonneg fun _ => norm_nonneg _)
    (abs_nonneg _)

theorem reduction_green (hs : HalfSpaceExtension)
    (hb : ∀ Ω : Set Euclidean3, ∀ hd : IsSmoothBoundedDomain Ω,
      WeakRegularity hd ∧ GreenFormula hd) :
    type_of% @OMA.S_mo_412149.main :=
  reduction_poincare hs fun Ω hd => ⟨poincare hd, hb Ω hd⟩

def meanTest (Ω : Set Euclidean3) (p : smoothTests) :=
  (∫ y in Ω, p.val y) / volume.real Ω

lemma domain_pos (hd : IsSmoothBoundedDomain Ω) : 0 < volume.real Ω :=
  ENNReal.toReal_pos (hd.1.measure_pos (μ := volume) hd.2.1.1).ne' hd.2.2.1.measure_lt_top.ne

lemma meanTest_sub (hd : IsSmoothBoundedDomain Ω) (p q : smoothTests) :
    meanTest Ω (p - q) = meanTest Ω p - meanTest Ω q := by
  unfold meanTest
  rw [← sub_div, ← integral_sub (int_bounded (test_smooth p).continuous hd.2.2.1)
    (int_bounded (test_smooth q).continuous hd.2.2.1)]
  rfl

lemma mean_cost (hd : IsSmoothBoundedDomain Ω) (p : smoothTests) (b : ℝ) :
    (∫ y in Ω, ‖p.val y - meanTest Ω p‖) ≤ 2 * ∫ y in Ω, ‖p.val y - b‖ := by
  have hp := (test_smooth p).continuous
  have h1 := int_bounded (μ := volume) (hp.sub (continuous_const (y := b))).norm hd.2.2.1
  have h2 := int_bounded (μ := volume) (continuous_const (y := ‖b - meanTest Ω p‖)) hd.2.2.1
  have he : (meanTest Ω p - b) * volume.real Ω = ∫ y in Ω, p.val y - b := by
    rw [meanTest, sub_mul, div_mul_cancel₀ _ (domain_pos hd).ne',
      integral_sub (int_bounded hp hd.2.2.1) (int_bounded continuous_const hd.2.2.1),
      setIntegral_const, smul_eq_mul, mul_comm b]
  refine (integral_mono (int_bounded (hp.sub continuous_const).norm hd.2.2.1)
    (h1.add h2) (fun y => ?_)).trans ?_
  · change ‖p.val y - meanTest Ω p‖ ≤ ‖p.val y - b‖ + ‖b - meanTest Ω p‖
    simpa only [dist_eq_norm] using dist_triangle (p.val y) b (meanTest Ω p)
  rw [integral_add' h1 h2, two_mul]
  refine add_le_add le_rfl ?_
  rw [setIntegral_const, smul_eq_mul, norm_sub_rev, mul_comm,
    ← Real.norm_of_nonneg (domain_pos hd).le, ← norm_mul, he]
  exact norm_integral_le_integral_norm _

lemma centered_bound (hd : IsSmoothBoundedDomain Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : smoothTests,
      (∫ y in Ω, ‖p.val y - meanTest Ω p‖) ≤ C * ‖gradMap hd p‖ := by
  obtain ⟨C, hC⟩ := poincare hd
  refine ⟨2 * (|C| + 1), by positivity, fun p => ?_⟩
  obtain ⟨b, hb⟩ := hC p
  rw [mul_assoc]
  exact (mean_cost hd p b).trans (mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (norm_nonneg _)))
    (by norm_num))

abbrev ScalarSpace (Ω : Set Euclidean3) := Lp ℝ 1 (volume.restrict Ω)

def scalarMap (hd : IsSmoothBoundedDomain Ω) (p : smoothTests) : ScalarSpace Ω :=
  (int_bounded (μ := volume) (test_smooth p).continuous hd.2.2.1).toL1 _

lemma scalar_ae (hd : IsSmoothBoundedDomain Ω) (p : smoothTests) :
    scalarMap hd p =ᵐ[volume.restrict Ω] p.val :=
  Integrable.coeFn_toL1 _

def normTest (Ω : Set Euclidean3) (p : smoothTests) := centered p (meanTest Ω p)

lemma scalar_dist (hd : IsSmoothBoundedDomain Ω) (p q : smoothTests) :
    dist (scalarMap hd (normTest Ω p)) (scalarMap hd (normTest Ω q)) =
      ∫ y in Ω, ‖(p - q : smoothTests).val y - meanTest Ω (p - q)‖ := by
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (scalarMap hd (normTest Ω p)) (scalarMap hd (normTest Ω q)),
    scalar_ae hd (normTest Ω p), scalar_ae hd (normTest Ω q)] with y hy hp hq
  rw [hy, Pi.sub_apply, hp, hq, meanTest_sub hd]
  change ‖p.val y - meanTest Ω p - (q.val y - meanTest Ω q)‖ =
    ‖p.val y - q.val y - (meanTest Ω p - meanTest Ω q)‖
  congr 1
  ring

end Neumann
end

/-!
Directional integration by parts and the interior Laplacian identity

The test function has support inside the domain. Its derivatives have the
same support restriction. A separate construction gives a smooth ambient
representative of the normal derivative for use in the boundary identity.
-/

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x : Euclidean3}

open Laplacian InnerProductSpace

def partialTest (p : smoothTests) (v : Euclidean3) : smoothTests :=
  ⟨fun y => fderiv ℝ p.val y v,
    ((test_smooth p).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const⟩

lemma partial_eq (p : smoothTests) (v y : Euclidean3) :
    (partialTest p v).val y = fderiv ℝ p.val y v := rfl

lemma second_eq (p : smoothTests) (v y : Euclidean3) :
    (partialTest (partialTest p v) v).val y = iteratedFDeriv ℝ 2 p.val y ![v, v] := by
  have hd := ((test_smooth p).fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
  have he := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v y)
  change fderiv ℝ (fun z => fderiv ℝ p.val z v) y v = _
  rw [he.fderiv, iteratedFDeriv_two_apply]
  simp

lemma test_ibp (hd : IsSmoothBoundedDomain Ω) (p q : smoothTests)
    (hs : tsupport q.val ⊆ Ω) (v : Euclidean3) :
    (∫ y in Ω, p.val y * (partialTest q v).val y) =
    -(∫ y in Ω, (partialTest p v).val y * q.val y) := by
  have hq : HasCompactSupport q.val :=
    (compact_closure hd).of_isClosed_subset (isClosed_tsupport _) (hs.trans subset_closure)
  have hq' : HasCompactSupport (partialTest q v).val := hq.fderiv_apply ℝ v
  have hi (f g : smoothTests) (hg : HasCompactSupport g.val) :
      Integrable (fun y => f.val y * g.val y) := by
    exact ((test_smooth f).continuous.mul (test_smooth g).continuous).integrable_of_hasCompactSupport
      hg.mul_left
  have he (f g : smoothTests) (hg : tsupport g.val ⊆ Ω) :
      (∫ y in Ω, f.val y * g.val y) = ∫ y, f.val y * g.val y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    exact fun y hy => mul_eq_zero_of_right _
      (image_eq_zero_of_notMem_tsupport (mt (@hg y) hy))
  rw [he p _ ((tsupport_fderiv_apply_subset ℝ v).trans hs), he _ q hs]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := p.val) (g := q.val) (v := v)
    (hi (partialTest p v) q hq) (hi p (partialTest q v) hq') (hi p q hq)
    (fun y _ => (test_smooth p).differentiable (by simp) y)
    (fun y _ => (test_smooth q).differentiable (by simp) y)

lemma grad_pair (hd : IsSmoothBoundedDomain Ω) (p q : smoothTests) :
    ⟪gradMap hd p, gradMap hd q⟫_ℝ =
    ∫ y in Ω, ⟪gradient p.val y, gradient q.val y⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(gradient_mem hd p).coeFn_toLp, (gradient_mem hd q).coeFn_toLp] with y hy hz
  exact congrArg₂ (inner ℝ) hy hz

lemma green_interior (hd : IsSmoothBoundedDomain Ω) (p q : smoothTests)
    (hs : tsupport q.val ⊆ Ω) :
    (∫ y in Ω, p.val y * laplacian q.val y) = -⟪gradMap hd p, gradMap hd q⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ Euclidean3
  let F := fun i y => p.val y * (partialTest (partialTest q (b i)) (b i)).val y
  let G := fun i y => (partialTest p (b i)).val y * (partialTest q (b i)).val y
  have hF (y) : p.val y * laplacian q.val y = ∑ i, F i y := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg (p.val y * ·) (second_eq q (b i) y).symm
  have hG (y) : ⟪gradient p.val y, gradient q.val y⟫_ℝ = ∑ i, G i y := by
    rw [← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (gradient q.val y), inner_gradient_left, inner_gradient_left]
    rfl
  have hi (f g : smoothTests) : IntegrableOn (fun y => f.val y * g.val y) Ω :=
    int_bounded ((test_smooth f).continuous.mul (test_smooth g).continuous) hd.2.2.1
  have hFi : ∀ i ∈ Finset.univ, IntegrableOn (F i) Ω :=
    fun i _ => hi p (partialTest (partialTest q (b i)) (b i))
  have hGi : ∀ i ∈ Finset.univ, IntegrableOn (G i) Ω :=
    fun i _ => hi (partialTest p (b i)) (partialTest q (b i))
  rw [grad_pair]
  simp_rw [hF, hG]
  rw [integral_finsetSum _ hFi, integral_finsetSum _ hGi, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => test_ibp hd p (partialTest q (b i))
    ((tsupport_fderiv_apply_subset ℝ _).trans hs) (b i)

lemma normal_representative (hd : IsSmoothBoundedDomain Ω) (p : smoothTests) :
    ∃ N, ContDiff ℝ ∞ N ∧ NormalData Ω N p.val := by
  classical
  choose W f hf using fun i : frontier Ω => hd.2.2.2 i.val i.property
  let n := fun (r : Euclidean3 → ℝ) (z : Euclidean3) =>
    fderiv ℝ p.val z (NormedSpace.normalize (gradient r z))
  let g := fun y => if h : y ∈ frontier Ω then n (f ⟨y, h⟩) y else 0
  have hg : SmoothBoundaryData Ω g := by
    intro y hy
    let i : frontier Ω := ⟨y, hy⟩
    have hr := hf i
    have hc := smooth_gradient hr.1 hr.2.2.1
    have he := (hc.continuousOn.continuousAt (hr.1.mem_nhds hr.2.1)).eventually_ne
      hr.2.2.2.2.1
    obtain ⟨U, hu, ho, hyu⟩ := _root_.mem_nhds_iff.mp (inter_mem (hr.1.mem_nhds hr.2.1) he)
    have hs : U ⊆ W i := fun _ hz => (hu hz).1
    have hn : ∀ z ∈ U, gradient (f i) z ≠ 0 := fun _ hz => (hu hz).2
    refine ⟨U, n (f i), ho, hyu, ?_, ?_⟩
    · have hD := ((test_smooth p).fderiv_right (m := ∞) (by simp)).contDiffOn (s := U)
      have hG := hc.mono hs
      exact hD.clm_apply (((hG.norm ℝ hn).inv (fun z hz =>
        norm_ne_zero_iff.mpr (hn z hz))).smul hG)
    · rintro z ⟨hz, hzU⟩
      have hk : LocalDefiningFunction Ω z (W i) (f i) :=
        ⟨hr.1, hs hzU, hr.2.2.1, boundary_zero hd.1 hr hz (hs hzU), hn z hzU, hr.2.2.2.2.2⟩
      simp only [g, dif_pos hz, n, same_normal (hf ⟨z, hz⟩) hk]
  obtain ⟨N, hN, he⟩ := extend_data hd hg
  refine ⟨N, hN, (normalData_iff hd).mpr fun y hy => ⟨_, _, hf ⟨y, hy⟩, ?_⟩⟩
  rw [← he hy]
  simp only [g, dif_pos hy, n]


end Neumann
end

/-!
Reconstruction of a potential

The Poincaré estimate controls differences of smooth functions with zero
mean by the distance between their gradients. Completeness gives a scalar
limit in L¹. Pairing with smooth tests identifies both its gradient and
its Laplacian in the sense of distributions.
-/

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x : Euclidean3}

open Laplacian

def Approximates (hd : IsSmoothBoundedDomain Ω) (u : ScalarSpace Ω) (w : FieldSpace Ω) :=
  ∃ p : ℕ → smoothTests, Tendsto (fun n => scalarMap hd (p n)) atTop (𝓝 u) ∧
    Tendsto (fun n => gradMap hd (p n)) atTop (𝓝 w)

lemma reconstruct (hd : IsSmoothBoundedDomain Ω) {w : FieldSpace Ω}
    (hw : w ∈ closure (range (gradMap hd))) :
    ∃ u, Approximates hd u w := by
  obtain ⟨v, hv, h⟩ := mem_closure_iff_seq_limit.mp hw
  choose p hp using hv
  let q := fun n => normTest Ω (p n)
  have hq (n) : gradMap hd (q n) = v n :=
    (centered_gradient hd _ _).trans (hp n)
  obtain ⟨C, hc, hC⟩ := centered_bound hd
  have hcau : CauchySeq (fun n => scalarMap hd (q n)) := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp h.cauchySeq (ε / C) (div_pos hε hc)
    refine ⟨N, fun n hn => ?_⟩
    unfold q
    rw [scalar_dist hd]
    apply lt_of_le_of_lt (hC (p n - p N))
    rw [map_sub, hp, hp, ← dist_eq_norm, mul_comm]
    exact (lt_div_iff₀ hc).mp (hN n hn)
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcau
  exact ⟨u, q, hu, by simp_rw [hq]; exact h⟩

lemma scalar_pair_limit (hd : IsSmoothBoundedDomain Ω) {u : ScalarSpace Ω}
    {p : ℕ → smoothTests} (hp : Tendsto (fun n => scalarMap hd (p n)) atTop (𝓝 u))
    {f : Euclidean3 → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ y in Ω, (p n).val y * f y) atTop (𝓝 (∫ y in Ω, u y * f y)) := by
  obtain ⟨M, hM⟩ := (compact_closure hd).exists_bound_of_continuousOn hf.continuousOn
  have hi : IntegrableOn (fun y => u y * f y) Ω := by
    apply Integrable.mono' ((L1.integrable_coeFn u).norm.mul_const M)
      ((Lp.aestronglyMeasurable u).mul hf.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem hd.1.measurableSet] with y hy
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_left (hM y (subset_closure hy)) (norm_nonneg _)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp hp).mul_const M
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => norm_nonneg _) (fun n => ?_)
  have hn : IntegrableOn (fun y => (p n).val y * f y) Ω := int_bounded (μ := volume) (hf := ((test_smooth (p n)).continuous.mul hf))
    hd.2.2.1
  rw [← integral_sub hn hi, L1.norm_eq_integral_norm, ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((L1.integrable_coeFn _).norm.mul_const M)
  filter_upwards [Lp.coeFn_sub (scalarMap hd (p n)) u, scalar_ae hd (p n),
    ae_restrict_mem hd.1.measurableSet] with y hy he hyΩ
  rw [← sub_mul, norm_mul, hy, Pi.sub_apply, he]
  exact mul_le_mul_of_nonneg_left (hM y (subset_closure hyΩ)) (norm_nonneg _)

def DistributionalGradient (Ω : Set Euclidean3) (u : ScalarSpace Ω) (w : FieldSpace Ω) :=
  ∀ q : smoothTests, tsupport q.val ⊆ Ω → ∀ v : Euclidean3,
    (∫ y in Ω, u y * fderiv ℝ q.val y v) = -(∫ y in Ω, ⟪w y, v⟫_ℝ * q.val y)

def DistributionallyHarmonic (Ω : Set Euclidean3) (u : ScalarSpace Ω) :=
  ∀ q : smoothTests, tsupport q.val ⊆ Ω → (∫ y in Ω, u y * laplacian q.val y) = 0

lemma potential_derivative (hd : IsSmoothBoundedDomain Ω) {u : ScalarSpace Ω}
    {w : FieldSpace Ω} (h : Approximates hd u w) : DistributionalGradient Ω u w := by
  obtain ⟨p, hp, hw⟩ := h
  intro q hs v
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hd.2.2.1.measure_lt_top⟩
  let F := fun y => q.val y • v
  have hc : Continuous F := (test_smooth q).continuous.smul continuous_const
  obtain ⟨C, hC⟩ := (compact_closure hd).exists_bound_of_continuousOn hc.continuousOn
  have hF : MemLp F 2 (volume.restrict Ω) := MemLp.of_bound hc.aestronglyMeasurable C
    ((ae_restrict_mem hd.1.measurableSet).mono fun y hy => hC y (subset_closure hy))
  have he (z : FieldSpace Ω) : ⟪z, hF.toLp _⟫_ℝ = ∫ y in Ω, ⟪z y, v⟫_ℝ * q.val y := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp] with y hy
    rw [hy, real_inner_smul_right, mul_comm]
  rw [← he]
  have ht := scalar_pair_limit hd hp (test_smooth (partialTest q v)).continuous
  refine tendsto_nhds_unique ht (Tendsto.congr' ?_
    (hw.inner (tendsto_const_nhds (x := hF.toLp _)) (𝕜 := ℝ)).neg)
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [he, test_ibp hd (p n) q hs v]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [(gradient_mem hd (p n)).coeFn_toLp] with y hy
  change ⟪((gradient_mem hd (p n)).toLp _) y, v⟫_ℝ * q.val y = _
  rw [hy, inner_gradient_left]
  rfl

theorem weak_potential (hd : IsSmoothBoundedDomain Ω) {w : FieldSpace Ω}
    {g : Euclidean3 → ℝ} (hw : WeakGradient hd g w) :
    ∃ u, Approximates hd u w ∧ DistributionalGradient Ω u w ∧ DistributionallyHarmonic Ω u := by
  obtain ⟨u, hu⟩ := reconstruct hd hw.1
  refine ⟨u, hu, potential_derivative hd hu, ?_⟩
  obtain ⟨p, hp, ht⟩ := hu
  intro q hq
  have hlim := scalar_pair_limit hd hp (lap_cont q)
  have hlim' := (ht.inner (tendsto_const_nhds (x := gradMap hd q)) (𝕜 := ℝ)).neg
  rw [hw.2, test_boundary_zero hd.1 q hq, neg_zero] at hlim'
  exact tendsto_nhds_unique hlim (hlim'.congr' (Eventually.of_forall fun n =>
    (green_interior hd (p n) q hq).symm))

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x : Euclidean3}

def node (k : ℕ) : ℝ := -(16 ^ k)

def Moments (a : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, HasSum (fun k => a k * node k ^ m) 1

def eulerCoeff : ℕ → ℝ
  | 0 => 1
  | k + 1 => -16 * eulerCoeff k / (16 ^ (k + 1) - 1)

lemma denom_bound (k : ℕ) : (15 : ℝ) ≤ 16 ^ (k + 1) - 1 := by
  have h := one_le_pow₀ (show (1 : ℝ) ≤ 16 by norm_num) (n := k)
  rw [pow_succ]
  linarith

lemma coeff_step (k : ℕ) :
    ‖eulerCoeff (k + 1)‖ = 16 * ‖eulerCoeff k‖ / (16 ^ (k + 1) - 1) := by
  rw [eulerCoeff, norm_div, norm_mul, norm_neg, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 16),
    Real.norm_of_nonneg (by linarith [denom_bound k] : (0 : ℝ) ≤ 16 ^ (k + 1) - 1)]

lemma coeff_bound (k : ℕ) : ‖eulerCoeff k‖ ≤ 2 ^ k := by
  induction k with
  | zero => simp [eulerCoeff]
  | succ k ih =>
    rw [coeff_step, div_le_iff₀ (by linarith [denom_bound k] : (0 : ℝ) < 16 ^ (k + 1) - 1)]
    have h := mul_le_mul_of_nonneg_left (denom_bound k) (by positivity : (0 : ℝ) ≤ 2 ^ (k + 1))
    apply le_trans _ h
    rw [pow_succ]
    linarith [norm_nonneg (eulerCoeff k)]

lemma coeff_summable (m : ℕ) :
    Summable (fun k => eulerCoeff k * node k ^ m) := by
  apply summable_of_ratio_norm_eventually_le (show (1 / 2 : ℝ) < 1 by norm_num)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 16)).eventually
    (eventually_ge_atTop (32 * 16 ^ m + 1))] with k hk
  have h : (32 : ℝ) * 16 ^ m ≤ 16 ^ (k + 1) - 1 := by
    rw [pow_succ]
    linarith [show (0 : ℝ) ≤ 16 ^ m by positivity]
  have he : node (k + 1) = 16 * node k := by unfold node; rw [pow_succ]; ring
  rw [norm_mul, coeff_step, he, mul_pow, norm_mul, norm_pow (16 : ℝ),
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 16), norm_mul, div_mul_eq_mul_div,
    div_le_iff₀ (by linarith [denom_bound k] : (0 : ℝ) < 16 ^ (k + 1) - 1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h
    (by positivity : (0 : ℝ) ≤ 1 / 2 * (‖eulerCoeff k‖ * ‖node k ^ m‖)))
  apply le_of_eq
  ring

def scaledCoeff (m k : ℕ) := eulerCoeff k * node k ^ m / 16 ^ k

lemma scaled_sum (m : ℕ) : Summable (scaledCoeff m) := by
  apply (coeff_summable m).norm.of_norm_bounded
  intro k
  rw [scaledCoeff, norm_div, norm_pow, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
  exact div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num))

lemma coeff_rec (m : ℕ) : (∑' k, eulerCoeff k * node k ^ m) =
    (1 - 16 ^ m) * ∑' k, scaledCoeff m k := by
  have hstep (k : ℕ) : eulerCoeff (k + 1) * node (k + 1) ^ m =
      scaledCoeff m (k + 1) - 16 ^ m * scaledCoeff m k := by
    have hn : (16 : ℝ) ^ (k + 1) - 1 ≠ 0 := by linarith [denom_bound k]
    have he : node (k + 1) = 16 * node k := by unfold node; rw [pow_succ]; ring
    unfold scaledCoeff
    rw [he, mul_pow, eulerCoeff]
    field_simp
    ring
  have he : (∑' k, eulerCoeff k * node k ^ m) =
      (1 - 16 ^ m) * ∑' k, scaledCoeff m k := by
    rw [(coeff_summable m).tsum_eq_zero_add, tsum_congr hstep,
      ((summable_nat_add_iff 1).mpr (scaled_sum m)).tsum_sub ((scaled_sum m).mul_left _),
      (scaled_sum m).tsum_mul_left, sub_mul, one_mul, ← add_sub_assoc]
    have hz : eulerCoeff 0 * node 0 ^ m = scaledCoeff m 0 := by simp [scaledCoeff]
    rw [hz, ← (scaled_sum m).tsum_eq_zero_add]
  exact he

lemma coeff_zero (m : ℕ) : (∑' k, eulerCoeff k * node k ^ m) = 0 := by
  induction m with
  | zero => rw [coeff_rec, pow_zero, sub_self, zero_mul]
  | succ m ih =>
    have ha (k) : scaledCoeff (m + 1) k = -(eulerCoeff k * node k ^ m) := by
      rw [scaledCoeff, pow_succ, ← mul_assoc, node, mul_neg, neg_div,
        mul_div_cancel_right₀ _ (by positivity)]
    rw [coeff_rec, tsum_congr ha, tsum_neg, ih, neg_zero, mul_zero]

def rawWeight (k : ℕ) := eulerCoeff k / (1 - node k)

lemma raw_summable (m : ℕ) : Summable (fun k => rawWeight k * node k ^ m) := by
  apply (coeff_summable m).norm.of_norm_bounded
  intro k
  have h : 1 ≤ 1 - node k := by simp [node]
  rw [rawWeight, div_mul_eq_mul_div, norm_div, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - node k)]
  exact div_le_self (norm_nonneg _) h

lemma raw_mass : 0 < ∑' k, rawWeight k := by
  have h := raw_summable 0
  simp only [pow_zero, mul_one] at h
  have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
  have hn (k : ℕ) : ‖rawWeight k‖ ≤ (1 / 8 : ℝ) ^ k := by
    rw [rawWeight, node, sub_neg_eq_add, norm_div, Real.norm_of_nonneg (by positivity :
      (0 : ℝ) ≤ 1 + 16 ^ k)]
    refine (div_le_div₀ (by positivity) (coeff_bound k) (by positivity)
      (show (16 : ℝ) ^ k ≤ 1 + 16 ^ k by linarith)).trans ?_
    rw [← div_pow, show (2 / 16 : ℝ) = 1 / 8 by norm_num]
  have h' := (summable_nat_add_iff 1).mpr h
  have he := (norm_tsum_le_tsum_norm h'.norm).trans
    (h'.norm.tsum_le_tsum (fun k => hn (k + 1)) ((summable_nat_add_iff 1).mpr hg))
  have hgeo := hg.tsum_eq_zero_add
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_zero] at hgeo
  rw [h.tsum_eq_zero_add]
  have hz : rawWeight 0 = 1 / 2 := by norm_num [rawWeight, node, eulerCoeff]
  rw [hz]
  rw [Real.norm_eq_abs] at he
  linarith [(abs_le.mp he).1]

lemma raw_identity (m : ℕ) : (∑' k, rawWeight k * node k ^ m) = ∑' k, rawWeight k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih, eq_comm, ← sub_eq_zero, ← (raw_summable m).tsum_sub (raw_summable (m + 1)),
      ← coeff_zero m]
    apply tsum_congr
    intro k
    rw [rawWeight, pow_succ]
    have hn : 1 - node k ≠ 0 := by rw [node, sub_neg_eq_add]; positivity
    field_simp

theorem seeley_weights : ∃ a, Moments a := by
  let s := ∑' k, rawWeight k
  refine ⟨fun k => s⁻¹ * rawWeight k, fun m => ?_⟩
  have h := ((raw_summable m).hasSum.mul_left s⁻¹)
  rw [raw_identity, inv_mul_cancel₀ raw_mass.ne'] at h
  simpa only [mul_assoc] using h

lemma moments_shift {a : ℕ → ℝ} (ha : Moments a) :
    Moments (fun k => a k * node k) := by
  intro m
  simpa only [pow_succ', mul_assoc] using ha (m + 1)

lemma moments_mass {a : ℕ → ℝ} (ha : Moments a) : HasSum a 1 := by
  simpa using ha 0

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x : Euclidean3}

variable {D : Euclidean3 →L[ℝ] ℝ} {v : Euclidean3} {f : Euclidean3 → ℝ} {a : ℕ → ℝ}
def lowerSide (D : Euclidean3 →L[ℝ] ℝ) := D ⁻¹' Iic 0
def upperSide (D : Euclidean3 →L[ℝ] ℝ) := D ⁻¹' Ici 0

def normalPart (D : Euclidean3 →L[ℝ] ℝ) (v : Euclidean3) := D.smulRight v
def tangentPart (D : Euclidean3 →L[ℝ] ℝ) (v : Euclidean3) :=
  ContinuousLinearMap.id ℝ Euclidean3 - normalPart D v

def reflectMap (D : Euclidean3 →L[ℝ] ℝ) (v : Euclidean3) (k : ℕ) :=
  tangentPart D v + node k • normalPart D v

lemma reflect_side (hv : D v = 1) (k : ℕ) :
    MapsTo (reflectMap D v k) (upperSide D) (lowerSide D) := by
  intro z hz
  change D (reflectMap D v k z) ≤ 0
  simp only [reflectMap, tangentPart, normalPart, add_apply,
    sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply,
    map_add, map_sub, map_smul, smul_eq_mul, hv, mul_one, sub_self, zero_add]
  exact mul_nonpos_of_nonpos_of_nonneg (by unfold node; simp) hz

lemma reflect_zero (hz : D x = 0) (v : Euclidean3) (k : ℕ) : reflectMap D v k x = x := by
  simp [reflectMap, tangentPart, normalPart, hz]

lemma lower_closed (D : Euclidean3 →L[ℝ] ℝ) : IsClosed (lowerSide D) :=
  isClosed_Iic.preimage D.continuous

lemma upper_closed (D : Euclidean3 →L[ℝ] ℝ) : IsClosed (upperSide D) :=
  isClosed_Ici.preimage D.continuous

lemma lower_unique (hD : Function.Surjective D) : UniqueDiffOn ℝ (lowerSide D) := by
  apply uniqueDiffOn_convex (convex_halfSpace_le D.isLinear 0)
  obtain ⟨z, hz⟩ := hD (-1)
  refine ⟨z, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact D.continuous.continuousAt.preimage_mem_nhds (Iic_mem_nhds (by rw [hz]; norm_num))

def SideTest (D : Euclidean3 →L[ℝ] ℝ) (f : Euclidean3 → ℝ) :=
  ContDiffOn ℝ ∞ f (lowerSide D) ∧ HasCompactSupport f

def sideDeriv (D : Euclidean3 →L[ℝ] ℝ) (f : Euclidean3 → ℝ) :=
  fderivWithin ℝ f (lowerSide D)

lemma side_smooth (hD : Function.Surjective D) (hf : SideTest D f) :
    ContDiffOn ℝ ∞ (sideDeriv D f) (lowerSide D) :=
  hf.1.fderivWithin (lower_unique hD) (by simp)

lemma side_zero (D : Euclidean3 →L[ℝ] ℝ) (hx : x ∉ tsupport f) : sideDeriv D f x = 0 := by
  have he : f =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [sideDeriv, (he.filter_mono (nhdsWithin_le_nhds (s := lowerSide D))).fderivWithin_eq
    he.eq_of_nhds, fderivWithin_const_apply]

lemma side_partial (hD : Function.Surjective D) (hf : SideTest D f) (w : Euclidean3) :
    SideTest D (fun y => sideDeriv D f y w) := by
  refine ⟨(side_smooth hD hf).clm_apply contDiffOn_const,
    hf.2.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport f))⟩
  intro y hy
  by_contra hn
  exact hy (by dsimp only; rw [side_zero D hn]; rfl)

lemma side_bound {E : Type*} [NormedAddCommGroup E] {g : Euclidean3 → E}
    (hc : ContinuousOn g (lowerSide D)) (hs : HasCompactSupport f)
    (hz : ∀ y ∉ tsupport f, g y = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ lowerSide D, ‖g y‖ ≤ M := by
  obtain ⟨M, hM⟩ := (hs.inter_right (lower_closed D)).exists_bound_of_continuousOn
    (hc.mono inter_subset_right)
  refine ⟨|M|, abs_nonneg _, fun y hy => ?_⟩
  by_cases hit : y ∈ tsupport f
  · exact (hM y ⟨hit, hy⟩).trans (le_abs_self M)
  · rw [hz y hit, norm_zero]
    exact abs_nonneg _

lemma side_cut {r : ℝ} (hr : 0 < r)
    (hf : ContDiffOn ℝ ∞ f (ball 0 r ∩ lowerSide D)) :
    ∃ g, SideTest D g ∧ EqOn f g (ball 0 (r / 4) ∩ lowerSide D) := by
  let b : ContDiffBump (0 : Euclidean3) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun y => b y * f y, ⟨?_, b.hasCompactSupport.mul_right⟩, ?_⟩
  · intro y hy
    by_cases hit : y ∈ tsupport (⇑b)
    · rw [b.tsupport_eq] at hit
      have hball : y ∈ ball 0 r := closedBall_subset_ball (show b.rOut < r by
        change r / 2 < r
        linarith) hit
      rw [inter_comm] at hf
      exact b.contDiff.contDiffWithinAt.mul
        ((contDiffWithinAt_inter (isOpen_ball.mem_nhds hball)).mp (hf y ⟨hy, hball⟩))
    · exact contDiffWithinAt_const.congr_of_eventuallyEq_of_mem
        ((away_zero (f := f) hit).filter_mono nhdsWithin_le_nhds) hy
  · rintro y ⟨hy, _⟩
    dsimp only
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]

def upperSum (D : Euclidean3 →L[ℝ] ℝ) (v : Euclidean3) (a : ℕ → ℝ) (f : Euclidean3 → ℝ)
    (x : Euclidean3) := ∑' k, a k * f (reflectMap D v k x)

lemma upper_control (hv : D v = 1) (ha : Moments a) (hf : SideTest D f) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ k, ∀ z ∈ upperSide D,
      ‖a k * f (reflectMap D v k z)‖ ≤ u k := by
  obtain ⟨M, _, hm⟩ := side_bound hf.1.continuousOn hf.2
    (fun _ h => image_eq_zero_of_notMem_tsupport h)
  refine ⟨_, (moments_mass ha).summable.norm.mul_right M, fun k z hz => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hm _ (reflect_side hv k hz)) (norm_nonneg _)

lemma upper_cont (hv : D v = 1) (ha : Moments a) (hf : SideTest D f) :
    ContinuousOn (upperSum D v a f) (upperSide D) := by
  obtain ⟨u, hu, h⟩ := upper_control hv ha hf
  exact continuousOn_tsum (fun k => continuousOn_const.mul
    (hf.1.continuousOn.comp (reflectMap D v k).continuous.continuousOn (reflect_side hv k))) hu h

end Neumann
end

/-!
Differentiation of the reflection series

The summable bound for the derivative uses the moments of orders zero
and one. The continuous derivative extends to the closed half-space.
-/

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x : Euclidean3}

variable {D : Euclidean3 →L[ℝ] ℝ} {v : Euclidean3} {f : Euclidean3 → ℝ} {a : ℕ → ℝ}
def reflectDeriv (D : Euclidean3 →L[ℝ] ℝ) (v : Euclidean3) (a : ℕ → ℝ)
    (f : Euclidean3 → ℝ) (k : ℕ) (z : Euclidean3) :=
  a k • (sideDeriv D f (reflectMap D v k z)).comp (reflectMap D v k)

def upperDeriv (D : Euclidean3 →L[ℝ] ℝ) (v : Euclidean3) (a : ℕ → ℝ)
    (f : Euclidean3 → ℝ) (z : Euclidean3) := ∑' k, reflectDeriv D v a f k z

lemma deriv_control (hD : Function.Surjective D) (hv : D v = 1) (ha : Moments a)
    (hf : SideTest D f) : ∃ u : ℕ → ℝ, Summable u ∧ ∀ k, ∀ z ∈ upperSide D,
      ‖reflectDeriv D v a f k z‖ ≤ u k := by
  obtain ⟨M, hM, hm⟩ := side_bound (side_smooth hD hf).continuousOn hf.2
    (fun _ h => side_zero D h)
  have h₁ := (moments_mass ha).summable.norm.mul_right (M * ‖tangentPart D v‖)
  have h₂ := (moments_mass (moments_shift ha)).summable.norm.mul_right (M * ‖normalPart D v‖)
  refine ⟨_, h₁.add h₂, fun k z hz => ?_⟩
  rw [reflectDeriv, norm_smul]
  have hbound := (sideDeriv D f (reflectMap D v k z)).opNorm_comp_le (reflectMap D v k)
  refine (mul_le_mul_of_nonneg_left (hbound.trans (mul_le_mul
    (hm _ (reflect_side hv k hz)) (norm_add_le _ _) (norm_nonneg _) hM)) (norm_nonneg _)).trans ?_
  rw [norm_smul, norm_mul]
  apply le_of_eq
  ring

lemma deriv_cont (hD : Function.Surjective D) (hv : D v = 1) (ha : Moments a)
    (hf : SideTest D f) : ContinuousOn (upperDeriv D v a f) (upperSide D) := by
  obtain ⟨u, hu, h⟩ := deriv_control hD hv ha hf
  apply continuousOn_tsum (f := reflectDeriv D v a f) _ hu h
  intro k
  exact (continuousOn_const (c := a k)).smul (((side_smooth hD hf).continuousOn.comp
    (reflectMap D v k).continuous.continuousOn (reflect_side hv k)).clm_comp (continuousOn_const (c := reflectMap D v k)))

lemma upper_within (hD : Function.Surjective D) (hv : D v = 1) (ha : Moments a)
    (hf : SideTest D f) (hx : x ∈ upperSide D) :
    HasFDerivWithinAt (upperSum D v a f) (upperDeriv D v a f x) (upperSide D) x := by
  let S := D ⁻¹' Ioi 0
  have ho : IsOpen S := isOpen_Ioi.preimage D.continuous
  have hc : Convex ℝ S := convex_halfSpace_gt D.isLinear 0
  have he : closure S = upperSide D := by
    unfold S
    rw [← (D.isOpenMap hD).preimage_closure_eq_closure_preimage
      D.continuous, closure_Ioi]
    rfl
  have hs : S ⊆ upperSide D := by rw [← he]; exact subset_closure
  have hd (y) (hy : y ∈ S) :
      HasFDerivAt (upperSum D v a f) (upperDeriv D v a f y) y := by
    obtain ⟨u, hu, h⟩ := deriv_control hD hv ha hf
    obtain ⟨w, hw, h'⟩ := upper_control hv ha hf
    refine hasFDerivAt_tsum_of_isPreconnected
      (f := fun k z => a k * f (reflectMap D v k z)) (f' := reflectDeriv D v a f)
      hu ho hc.isPreconnected ?_ (fun k z hz => h k z (hs hz)) hy
      (hw.of_norm_bounded fun k => h' k y (hs hy)) hy
    intro k z hz
    have ht := (hf.1.differentiableOn (by simp) _ (reflect_side hv k (hs hz))).hasFDerivWithinAt
    exact ((ht.comp z (reflectMap D v k).hasFDerivAt.hasFDerivWithinAt
      (reflect_side hv k)).hasFDerivAt (mem_of_superset (ho.mem_nhds hz) hs)).const_mul _
  rw [← he]
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) hc ho
    (fun y hy => (upper_cont hv ha hf y (he ▸ hy)).mono hs) ?_
  exact ((deriv_cont hD hv ha hf x hx).mono hs).tendsto.congr'
    ((eventually_mem_nhdsWithin).mono fun y hy => (hd y hy).fderiv.symm)

lemma upper_eval (hD : Function.Surjective D) (hv : D v = 1) (ha : Moments a)
    (hf : SideTest D f) (hx : x ∈ upperSide D) (w : Euclidean3) :
    upperDeriv D v a f x w =
      upperSum D v a (fun z => sideDeriv D f z (tangentPart D v w)) x +
      upperSum D v (fun k => a k * node k) (fun z => sideDeriv D f z (normalPart D v w)) x := by
  obtain ⟨u, hu, h⟩ := deriv_control hD hv ha hf
  have hd : Summable (fun k => reflectDeriv D v a f k x) :=
    hu.of_norm_bounded fun k => h k x hx
  obtain ⟨u₁, h₁, hb₁⟩ := upper_control hv ha (side_partial hD hf (tangentPart D v w))
  obtain ⟨u₂, h₂, hb₂⟩ := upper_control hv (moments_shift ha) (side_partial hD hf (normalPart D v w))
  have hs₁ := h₁.of_norm_bounded (fun k => hb₁ k x hx)
  have hs₂ := h₂.of_norm_bounded (fun k => hb₂ k x hx)
  unfold upperSum
  refine ((ContinuousLinearMap.apply ℝ ℝ w).map_tsum hd).trans ?_
  rw [← hs₁.tsum_add hs₂]
  apply tsum_congr
  intro k
  change reflectDeriv D v a f k x w = _
  simp only [reflectDeriv, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    reflectMap, add_apply, map_add, map_smul]
  ring

lemma upper_zero (ha : Moments a) (hz : D x = 0) (v : Euclidean3) (f : Euclidean3 → ℝ) :
    upperSum D v a f x = f x := by
  simp only [upperSum, reflect_zero hz, (moments_mass ha).summable.tsum_mul_right,
    (moments_mass ha).tsum_eq, one_mul]

lemma deriv_zero (hD : Function.Surjective D) (hv : D v = 1) (ha : Moments a)
    (hf : SideTest D f) (hz : D x = 0) : upperDeriv D v a f x = sideDeriv D f x := by
  ext w
  rw [upper_eval hD hv ha hf (show x ∈ upperSide D from hz.ge), upper_zero ha hz,
    upper_zero (moments_shift ha) hz, ← map_add]
  simp [tangentPart]

def extendSide (D : Euclidean3 →L[ℝ] ℝ) (v : Euclidean3) (a : ℕ → ℝ)
    (f : Euclidean3 → ℝ) (z : Euclidean3) :=
  if D z ≤ 0 then f z else upperSum D v a f z

def extendDeriv (D : Euclidean3 →L[ℝ] ℝ) (v : Euclidean3) (a : ℕ → ℝ)
    (f : Euclidean3 → ℝ) (z : Euclidean3) :=
  if D z ≤ 0 then sideDeriv D f z else upperDeriv D v a f z


end Neumann
end

/-!
Smooth extension from a closed half-space

The reflection series meets the original function and its first derivative
on the separating plane. Differentiate in a fixed direction and split that
direction into a tangent vector and a multiple of the chosen transverse
vector. The tangent term uses the original weights. The transverse term
multiplies each weight by its reflection factor.

Both weight sequences satisfy every moment identity, so induction gives
all orders of differentiability. A compactly supported cutoff reduces a
half-ball to this construction.

The last two results record how the extension and the reconstructed
potential enter the Neumann problem.
-/

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x : Euclidean3}

variable {D : Euclidean3 →L[ℝ] ℝ} {v : Euclidean3} {f : Euclidean3 → ℝ} {a : ℕ → ℝ}

lemma lower_agree (D : Euclidean3 →L[ℝ] ℝ) (v : Euclidean3) (a : ℕ → ℝ)
    (f : Euclidean3 → ℝ) : EqOn (extendSide D v a f) f (lowerSide D) :=
  fun _ hz => if_pos hz

lemma upper_agree (ha : Moments a) (D : Euclidean3 →L[ℝ] ℝ) (v : Euclidean3)
    (f : Euclidean3 → ℝ) : EqOn (extendSide D v a f) (upperSum D v a f) (upperSide D) := by
  intro y hy
  unfold extendSide
  split_ifs with h
  · exact (upper_zero ha (le_antisymm h hy) v f).symm
  · rfl

lemma sides_cover (D : Euclidean3 →L[ℝ] ℝ) : lowerSide D ∪ upperSide D = univ :=
  eq_univ_of_forall fun y => le_total (D y) 0

lemma extension_cont (hv : D v = 1) (ha : Moments a) (hf : SideTest D f) :
    Continuous (extendSide D v a f) := by
  rw [← continuousOn_univ, ← sides_cover D]
  exact (hf.1.continuousOn.congr (lower_agree D v a f)).union_of_isClosed
    ((upper_cont hv ha hf).congr (upper_agree ha D v f)) (lower_closed D) (upper_closed D)

lemma extension_deriv (hD : Function.Surjective D) (hv : D v = 1) (ha : Moments a)
    (hf : SideTest D f) (y : Euclidean3) :
    HasFDerivAt (extendSide D v a f) (extendDeriv D v a f y) y := by
  rw [← hasFDerivWithinAt_univ, ← sides_cover D]
  apply HasFDerivWithinAt.union
  · by_cases hy : y ∈ lowerSide D
    · rw [extendDeriv, if_pos (show D y ≤ 0 from hy)]
      exact (hf.1.differentiableOn (by simp) y hy).hasFDerivWithinAt.congr
        (lower_agree D v a f) (lower_agree D v a f hy)
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [(lower_closed D).closure_eq])
  · by_cases hy : y ∈ upperSide D
    · have he : extendDeriv D v a f y = upperDeriv D v a f y := by
        unfold extendDeriv
        split_ifs with h
        · exact (deriv_zero hD hv ha hf (le_antisymm h hy)).symm
        · rfl
      rw [he]
      exact (upper_within hD hv ha hf hy).congr (upper_agree ha D v f) (upper_agree ha D v f hy)
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [(upper_closed D).closure_eq])

lemma extension_partial (hD : Function.Surjective D) (hv : D v = 1) (ha : Moments a)
    (hf : SideTest D f) (w : Euclidean3) :
    (fun y => fderiv ℝ (extendSide D v a f) y w) =
      extendSide D v a (fun z => sideDeriv D f z (tangentPart D v w)) +
      extendSide D v (fun k => a k * node k) (fun z => sideDeriv D f z (normalPart D v w)) := by
  funext y
  rw [(extension_deriv hD hv ha hf y).fderiv, Pi.add_apply, extendDeriv, extendSide, extendSide]
  split_ifs with h
  · rw [← map_add]
    simp [tangentPart]
  · exact upper_eval hD hv ha hf (show y ∈ upperSide D from le_of_not_ge h) w

lemma extension_smooth (hD : Function.Surjective D) (hv : D v = 1) (ha : Moments a)
    (hf : SideTest D f) : ContDiff ℝ ∞ (extendSide D v a f) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing f a with
  | zero => exact contDiff_zero.mpr (extension_cont hv ha hf)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun y => (extension_deriv hD hv ha hf y).differentiableAt, by simp, fun w => ?_⟩
    rw [extension_partial hD hv ha hf w]
    exact (ih ha (side_partial hD hf _)).add (ih (moments_shift ha) (side_partial hD hf _))

theorem seeley : HalfSpaceExtension := by
  intro D hD r hr f hf
  obtain ⟨v, hv⟩ := hD 1
  obtain ⟨a, ha⟩ := seeley_weights
  obtain ⟨g, hg, he⟩ := side_cut (D := D) hr hf
  refine ⟨ball 0 (r / 4), extendSide D v a g, isOpen_ball, mem_ball_self (by positivity),
    (extension_smooth hD hv ha hg).contDiffOn, ?_⟩
  rintro y ⟨⟨_, hy⟩, hb⟩
  exact (he ⟨hb, hy⟩).trans (lower_agree D v a g hy).symm

theorem reduction_regular_green
    (hb : ∀ Ω : Set Euclidean3, ∀ hd : IsSmoothBoundedDomain Ω,
      WeakRegularity hd ∧ GreenFormula hd) :
    type_of% @OMA.S_mo_412149.main :=
  reduction_green seeley hb

def BoundaryBootstrap (hd : IsSmoothBoundedDomain Ω) : Prop :=
  ∀ g : Euclidean3 → ℝ, ContDiff ℝ ∞ g → ∀ w : FieldSpace Ω, WeakGradient hd g w →
    ∀ u : ScalarSpace Ω, Approximates hd u w → DistributionalGradient Ω u w →
      DistributionallyHarmonic Ω u → ∃ F, SmoothToBoundary Ω F ∧
        gradient F =ᵐ[volume.restrict Ω] w

lemma regularity_of_bootstrap (hd : IsSmoothBoundedDomain Ω)
    (h : BoundaryBootstrap hd) : WeakRegularity hd := by
  intro g hg w hw
  obtain ⟨u, hu, hgrad, hlap⟩ := weak_potential hd hw
  exact h g hg w hw u hu hgrad hlap

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x : Euclidean3}

def coordTest (v : Euclidean3) : smoothTests :=
  ⟨innerSL ℝ v, (innerSL ℝ v).contDiff (n := ∞)⟩

def FluxOn (Ω U : Set Euclidean3) (b : ℝ) :=
  ∀ v : Euclidean3, ∀ n : Euclidean3 → ℝ, Continuous n → NormalData Ω n (coordTest v).val →
    ∀ q : smoothTests, tsupport q.val ⊆ U →
      (∫ y in Ω, (partialTest q v).val y) =
        b * ∫ y in frontier Ω, n y * q.val y ∂surfaceMeasure

def BoundaryFlux (Ω : Set Euclidean3) :=
  ∃ b : ℝ, 0 < b ∧ ∀ y ∈ frontier Ω, ∃ U, IsOpen U ∧ y ∈ U ∧ FluxOn Ω U b

lemma interior_flux (hd : IsSmoothBoundedDomain Ω) (b : ℝ) : FluxOn Ω Ω b := by
  intro v n _ _ q hq
  let p : smoothTests := ⟨fun _ => 1, (show ContDiff ℝ ∞ (fun _ : Euclidean3 => (1 : ℝ)) from contDiff_const)⟩
  have h := test_ibp hd p q hq v
  rw [test_boundary_zero hd.1 q hq n, mul_zero]
  simpa [p, partial_eq] using h

lemma flux_cover (hd : IsSmoothBoundedDomain Ω) {b : ℝ}
    (hb : ∀ y ∈ frontier Ω, ∃ U, IsOpen U ∧ y ∈ U ∧ FluxOn Ω U b) :
    ∀ y ∈ closure Ω, ∃ U, IsOpen U ∧ y ∈ U ∧ FluxOn Ω U b := by
  intro y hy
  by_cases h : y ∈ Ω
  · exact ⟨Ω, hd.1, h, interior_flux hd b⟩
  · exact hb y (by rw [hd.1.frontier_eq]; exact ⟨hy, h⟩)

lemma split_test (hd : IsSmoothBoundedDomain Ω) {b : ℝ}
    (hb : ∀ y ∈ frontier Ω, ∃ U, IsOpen U ∧ y ∈ U ∧ FluxOn Ω U b)
    (q : smoothTests) :
    ∃ (s : Finset (closure Ω)) (p : s → smoothTests),
      EqOn (fun y => ∑ i, (p i).val y) q.val (closure Ω) ∧
      ∀ i, ∃ U, tsupport (p i).val ⊆ U ∧ FluxOn Ω U b := by
  classical
  choose W ho hw hF using fun i : closure Ω => flux_cover hd hb i.val i.property
  obtain ⟨s, c, hc, hs, _, hone⟩ := finite_partition (compact_closure hd) W ho hw
  let p := fun i : s => (⟨fun y => c i y * q.val y, (hc i).mul (test_smooth q)⟩ : smoothTests)
  refine ⟨s, p, ?_, fun i => ⟨W i.val, ?_, hF i.val⟩⟩
  · intro y hy
    change (∑ i : s, c i y * q.val y) = q.val y
    rw [← Finset.sum_mul, hone y hy, one_mul]
  · exact (tsupport_mul_subset_left (f := c i) (g := q.val)).trans (hs i)

lemma flux_global (hd : IsSmoothBoundedDomain Ω) {b : ℝ}
    (hb : ∀ y ∈ frontier Ω, ∃ U, IsOpen U ∧ y ∈ U ∧ FluxOn Ω U b) :
    FluxOn Ω univ b := by
  classical
  intro v n hn hN q _
  obtain ⟨s, p, he, hp⟩ := split_test hd hb q
  have hD : EqOn (partialTest q v).val (fun y => ∑ i, (partialTest (p i) v).val y) Ω := by
    intro y hy
    have he' := he.eventuallyEq_of_mem (mem_of_superset (hd.1.mem_nhds hy) subset_closure)
    have h := HasFDerivAt.fun_sum (u := Finset.univ) (A := fun i => (p i).val)
      (fun i _ => ((test_smooth (p i)).differentiable (by simp) y).hasFDerivAt)
    rw [partial_eq, ← he'.fderiv_eq, h.fderiv, sum_apply]
    rfl
  have hS : EqOn (fun y => n y * q.val y) (fun y => ∑ i, n y * (p i).val y) (frontier Ω) := by
    intro y hy
    dsimp only
    rw [← he (frontier_subset_closure hy), Finset.mul_sum]
  have hi (i : s) (_ : i ∈ Finset.univ) : IntegrableOn (partialTest (p i) v).val Ω :=
    int_bounded (test_smooth _).continuous hd.2.2.1
  have hj (i : s) (_ : i ∈ Finset.univ) :
      IntegrableOn (fun y => n y * (p i).val y) (frontier Ω) surfaceMeasure :=
    boundary_integrable hd (hn.mul (test_smooth (p i)).continuous)
  rw [setIntegral_congr_fun hd.1.measurableSet hD, setIntegral_congr_fun
    isClosed_frontier.measurableSet hS, integral_finsetSum _ hi, integral_finsetSum _ hj,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨U, hu, hf⟩ := hp i
  exact hf v n hn hN (p i) hu

lemma normal_coord {n : Euclidean3 → ℝ} {v : Euclidean3}
    (hn : NormalData Ω n (coordTest v).val) (hx : x ∈ frontier Ω)
    {r : Euclidean3 → ℝ} (hr : LocalDefiningFunction Ω x U r) :
    ⟪v, NormedSpace.normalize (gradient r x)⟫_ℝ = n x := by
  have h := hn x hx U r hr
  change fderiv ℝ (innerSL ℝ v) x (gradient r x) = _ at h
  rw [(innerSL ℝ v).fderiv] at h
  change ⟪v, gradient r x⟫_ℝ = _ at h
  rw [NormedSpace.normalize, real_inner_smul_right, h,
    inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hr.2.2.2.2.1)]

lemma normal_expansion (hd : IsSmoothBoundedDomain Ω) (p : smoothTests)
    {N : Euclidean3 → ℝ} (hN : NormalData Ω N p.val)
    {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ Euclidean3) (n : ι → Euclidean3 → ℝ)
    (hn : ∀ i, NormalData Ω (n i) (coordTest (e i)).val) (hx : x ∈ frontier Ω) :
    (∑ i, (partialTest p (e i)).val x * n i x) = N x := by
  obtain ⟨U, r, hr, he⟩ := (normalData_iff hd).mp hN x hx
  rw [← he, ← inner_gradient_left, ← e.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_gradient_left, normal_coord (hn i) hx hr]
  rfl

def currentTest (p q : smoothTests) (v : Euclidean3) : smoothTests :=
  ⟨fun y => (partialTest p v).val y * q.val y,
    (test_smooth (partialTest p v)).mul (test_smooth q)⟩

lemma current_deriv (p q : smoothTests) (v y : Euclidean3) :
    (partialTest (currentTest p q v) v).val y =
      (partialTest p v).val y * (partialTest q v).val y +
        q.val y * iteratedFDeriv ℝ 2 p.val y ![v, v] := by
  change fderiv ℝ (fun z => (partialTest p v).val z * q.val z) y v = _
  rw [fderiv_fun_mul ((test_smooth (partialTest p v)).differentiable (by simp) y)
    ((test_smooth q).differentiable (by simp) y), add_apply, smul_apply, smul_apply,
    ← second_eq]
  rfl

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x : Euclidean3}

open InnerProductSpace Laplacian

lemma sum_current (p q : smoothTests) {ι : Type} [Fintype ι]
    (e : OrthonormalBasis ι ℝ Euclidean3) (y : Euclidean3) :
    (∑ i, (partialTest (currentTest p q (e i)) (e i)).val y) =
      ⟪gradient p.val y, gradient q.val y⟫_ℝ + laplacian p.val y * q.val y := by
  simp_rw [current_deriv]
  rw [Finset.sum_add_distrib, ← e.sum_inner_mul_inner, laplacian_eq_iteratedFDeriv_orthonormalBasis
    p.val e, mul_comm _ (q.val y), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (gradient q.val y), inner_gradient_left, inner_gradient_left]
  rfl

lemma boundary_current (hd : IsSmoothBoundedDomain Ω) (p q : smoothTests)
    {N : Euclidean3 → ℝ} (hN : NormalData Ω N p.val)
    {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ Euclidean3) (n : ι → Euclidean3 → ℝ)
    (hn : ∀ i, NormalData Ω (n i) (coordTest (e i)).val) (hx : x ∈ frontier Ω) :
    (∑ i, n i x * (currentTest p q (e i)).val x) = N x * q.val x := by
  rw [← normal_expansion hd p hN e n hn hx, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change n i x * ((partialTest p (e i)).val x * q.val x) = _
  ring

lemma integrated_current (hd : IsSmoothBoundedDomain Ω) (p q : smoothTests)
    {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ Euclidean3) :
    (∑ i, ∫ y in Ω, (partialTest (currentTest p q (e i)) (e i)).val y) =
      ⟪gradMap hd p, gradMap hd q⟫_ℝ + ∫ y in Ω, laplacian p.val y * q.val y := by
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      IntegrableOn (partialTest (currentTest p q (e i)) (e i)).val Ω :=
    int_bounded (test_smooth _).continuous hd.2.2.1
  have h₁ : IntegrableOn (fun y => ⟪gradient p.val y, gradient q.val y⟫_ℝ) Ω :=
    int_bounded ((grad_cont p).inner (grad_cont q)) hd.2.2.1
  have h₂ : IntegrableOn (fun y => laplacian p.val y * q.val y) Ω :=
    int_bounded ((lap_cont p).mul (test_smooth q).continuous) hd.2.2.1
  rw [← integral_finsetSum _ hi, grad_pair, ← integral_add h₁ h₂]
  exact integral_congr_ae (Eventually.of_forall (sum_current p q e))

lemma green_of_flux (hd : IsSmoothBoundedDomain Ω) (hf : BoundaryFlux Ω) : GreenFormula hd := by
  classical
  obtain ⟨b, hb, h⟩ := hf
  have hall := flux_global hd h
  let e := stdOrthonormalBasis ℝ Euclidean3
  choose n hc hn using fun i => normal_representative hd (coordTest (e i))
  refine ⟨b, hb, fun p => ?_⟩
  obtain ⟨N, hN, ht⟩ := normal_representative hd p
  refine ⟨N, hN.continuous, ht, fun q => ?_⟩
  have hI (i) (_ : i ∈ Finset.univ) : IntegrableOn
      (fun y => n i y * (currentTest p q (e i)).val y) (frontier Ω) surfaceMeasure :=
    boundary_integrable hd ((hc i).continuous.mul (test_smooth _).continuous)
  have he : EqOn (fun y => N y * q.val y)
      (fun y => ∑ i, n i y * (currentTest p q (e i)).val y) (frontier Ω) :=
    fun _ hy => (boundary_current hd p q ht e n hn hy).symm
  rw [eq_sub_iff_add_eq, ← integrated_current hd p q e,
    setIntegral_congr_fun isClosed_frontier.measurableSet he, integral_finsetSum _ hI,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hall (e i) (n i) (hc i).continuous (hn i)
    (currentTest p q (e i)) (subset_univ _)

abbrev BasePlane := EuclideanSpace ℝ (Fin 2)

def planeScale : NNReal :=
  Measure.addHaarScalarFactor (volume : Measure BasePlane) (Measure.hausdorffMeasure (↑(2 : ℕ) : ℝ))

lemma plane_scale_pos : 0 < planeScale :=
  pos_iff_ne_zero.mpr (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero 2)

/-- The conversion factor from the measure in the problem to the Euclidean
Hausdorff measure is independent of the domain and the tangent plane.
Its numerical value is unnecessary for the zero flux condition. -/
def areaScale : ℝ := (planeScale : ℝ) / (Real.pi / 4)

lemma area_scale_pos : 0 < areaScale :=
  div_pos (by exact_mod_cast plane_scale_pos) (by positivity)

lemma area_scale_integral (s : Set Euclidean3) (f : Euclidean3 → ℝ) :
    (∫ y in s, f y ∂Measure.euclideanHausdorffMeasure 2) =
      areaScale * ∫ y in s, f y ∂surfaceMeasure := by
  rw [Measure.euclideanHausdorffMeasure_def, surfaceMeasure, Measure.restrict_smul,
    Measure.restrict_smul, integral_smul_nnreal_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), NNReal.smul_def, smul_eq_mul, smul_eq_mul,
    areaScale, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  norm_num [planeScale]

/-- The local scalar divergence identity uses Euclidean area. -/
def EuclideanFlux (Ω U : Set Euclidean3) :=
  ∀ v : Euclidean3, ∀ n : Euclidean3 → ℝ, Continuous n → NormalData Ω n (coordTest v).val →
    ∀ q : smoothTests, tsupport q.val ⊆ U →
      (∫ y in Ω, (partialTest q v).val y) =
        ∫ y in frontier Ω, n y * q.val y ∂Measure.euclideanHausdorffMeasure 2

def PatchFlux (Ω : Set Euclidean3) :=
  ∀ y ∈ frontier Ω, ∃ U, IsOpen U ∧ y ∈ U ∧ EuclideanFlux Ω U

lemma green_of_patch (hd : IsSmoothBoundedDomain Ω) (hp : PatchFlux Ω) : GreenFormula hd := by
  refine green_of_flux hd ⟨areaScale, area_scale_pos, fun y hy => ?_⟩
  obtain ⟨U, ho, hu, h⟩ := hp y hy
  refine ⟨U, ho, hu, fun v n hc hn q hq => ?_⟩
  rw [h v n hc hn q hq, area_scale_integral]

theorem reduction_patch
    (hb : ∀ Ω : Set Euclidean3, ∀ hd : IsSmoothBoundedDomain Ω,
      BoundaryBootstrap hd ∧ PatchFlux Ω) : type_of% @OMA.S_mo_412149.main := by
  apply reduction_regular_green
  intro A hd
  obtain ⟨hr, hg⟩ := hb A hd
  exact ⟨regularity_of_bootstrap hd hr, green_of_patch hd hg⟩

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x : Euclidean3}

open scoped ENNReal NNReal
variable {s t : Set BasePlane} {F G : BasePlane → Euclidean3} {K : ℝ}

def ExpandsOn (F : BasePlane → Euclidean3) (s : Set BasePlane) :=
  ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ dist (F x) (F y)

lemma expands_inj (h : ExpandsOn F s) : InjOn F s := by
  intro x hx y hy he
  have hd := h x hx y hy
  rw [he, dist_self] at hd
  exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)

lemma area_compare (hk : 1 < K) (hi : InjOn G s)
    (hle : ∀ x ∈ s, ∀ y ∈ s, dist (F x) (F y) ≤ K * dist (G x) (G y)) :
    Measure.euclideanHausdorffMeasure 2 (F '' s) ≤
      ENNReal.ofReal K ^ 2 * Measure.euclideanHausdorffMeasure 2 (G '' s) := by
  let L := F ∘ Function.invFunOn G s
  have he (x) (hx : x ∈ s) : L (G x) = F x := by
    rw [show L = F ∘ _ from rfl, Function.comp_apply, hi.leftInvOn_invFunOn hx]
  let k : ℝ≥0 := ⟨K, by linarith⟩
  have hL : LipschitzOnWith k L (G '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [he x hx, he y hy]
    exact hle x hx y hy
  have heq : L '' (G '' s) = F '' s := by
    rw [image_image]
    exact image_congr he
  have hb := hL.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2)
  rw [heq, ENNReal.rpow_two, ← ENNReal.ofReal_coe_nnreal] at hb
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, ENNReal.smul_def,
    smul_eq_mul, Nat.cast_ofNat]
  rw [mul_left_comm]
  exact mul_le_mul_right hb _

def jac (A : BasePlane →L[ℝ] Euclidean3) := A.toLinearMap.normDet

lemma plane_area (A : BasePlane →L[ℝ] Euclidean3) (s : Set BasePlane) :
    Measure.euclideanHausdorffMeasure 2 (A '' s) = ENNReal.ofReal (jac A) * volume s := by
  simpa only [BasePlane, finrank_euclideanSpace_fin] using!
    A.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume s

lemma jac_pos {A : BasePlane →L[ℝ] Euclidean3} (ha : ExpandsOn A univ) :
    0 < jac A := by
  have hi : Function.Injective A := injOn_univ.mp (expands_inj ha)
  have hn : A.toLinearMap.normDet ≠ 0 := (A.toLinearMap.normDet_ne_zero_tfae.out 4 0).mp hi
  exact lt_of_le_of_ne A.toLinearMap.normDet_nonneg hn.symm

lemma near_norm {x y : Euclidean3} {r : ℝ} (hp : 0 < K - 1)
    (hb : ‖x - y‖ ≤ (K - 1) * r) (ha : r ≤ ‖y‖) : ‖x‖ ≤ K * ‖y‖ := by
  have h := (norm_sub_norm_le x y).trans (hb.trans (mul_le_mul_of_nonneg_left ha hp.le))
  rw [sub_mul, one_mul] at h
  exact (sub_le_sub_iff_right _).mp h

lemma distortion (hk : 1 < K) {A : BasePlane →L[ℝ] Euclidean3}
    (ha : ExpandsOn A univ) (hf : ExpandsOn F s) {z : BasePlane}
    (hd : HasStrictFDerivAt F A z) :
    ∃ U ∈ 𝓝 z, ∀ x ∈ s ∩ U, ∀ y ∈ s ∩ U,
      dist (F x) (F y) ≤ K * dist (A x) (A y) ∧
      dist (A x) (A y) ≤ K * dist (F x) (F y) := by
  have hp := sub_pos.mpr hk
  obtain ⟨u, hu, h⟩ := hd.approximates_deriv_on_nhds (c := ⟨K - 1, hp.le⟩) (Or.inr hp)
  refine ⟨u, hu, fun x hx y hy => ?_⟩
  have hb : ‖F x - F y - A (x - y)‖ ≤ (K - 1) * ‖x - y‖ := h x hx.2 y hy.2
  rw [map_sub] at hb
  have h₁ := ha x (mem_univ _) y (mem_univ _)
  have h₂ := hf x hx.1 y hy.1
  simp only [dist_eq_norm] at h₁ h₂ ⊢
  refine ⟨near_norm hp hb h₁, ?_⟩
  rw [norm_sub_rev] at hb
  exact near_norm hp hb h₂

def areaMass (F : BasePlane → Euclidean3) (s : Set BasePlane) :=
  Measure.euclideanHausdorffMeasure 2 (F '' s)

def jacMass (J : BasePlane → ℝ) (s : Set BasePlane) :=
  ∫⁻ z in s, ENNReal.ofReal (J z)

def AreaBounds (F : BasePlane → Euclidean3) (J : BasePlane → ℝ) (K : ℝ) (s : Set BasePlane) :=
  areaMass F s ≤ ENNReal.ofReal K ^ 3 * jacMass J s ∧
  jacMass J s ≤ ENNReal.ofReal K ^ 3 * areaMass F s

lemma jac_compare {J : BasePlane → ℝ} {c : ℝ} (hk : 1 < K) (ht : MeasurableSet t)
    (h : ∀ y ∈ t, c ≤ K * J y ∧ J y ≤ K * c) :
    ENNReal.ofReal c * volume t ≤ ENNReal.ofReal K * jacMass J t ∧
    jacMass J t ≤ ENNReal.ofReal K * (ENNReal.ofReal c * volume t) := by
  unfold jacMass
  rw [← setLIntegral_const, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hp : 0 ≤ K := by linarith
  constructor
  · apply setLIntegral_mono' ht
    intro y hy
    rw [← ENNReal.ofReal_mul hp]
    exact ENNReal.ofReal_le_ofReal (h y hy).1
  · apply setLIntegral_mono' ht
    intro y hy
    rw [← ENNReal.ofReal_mul hp]
    exact ENNReal.ofReal_le_ofReal (h y hy).2

lemma area_local {J : BasePlane → ℝ} (hk : 1 < K) (hf : ExpandsOn F s)
    {A : BasePlane →L[ℝ] Euclidean3} (ha : ExpandsOn A univ)
    {z : BasePlane} (hz : z ∈ s) (hd : HasStrictFDerivAt F A z)
    (he : J z = jac A) (hc : ContinuousOn J s) :
    ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ t ⊆ s ∩ U, MeasurableSet t → AreaBounds F J K t := by
  obtain ⟨U, hU, h⟩ := distortion hk ha hf hd
  have hp : J z < K * J z := by nlinarith [jac_pos ha, show 0 < J z by rw [he]; exact jac_pos ha]
  have h₁ := ((show ContinuousWithinAt (fun _ => K) s z from continuousWithinAt_const).mul (hc z hz)).eventually (lt_mem_nhds hp)
  have h₂ := (hc z hz).eventually (gt_mem_nhds hp)
  have h₀ : ∀ᶠ y in 𝓝[s] z, y ∈ U := mem_nhdsWithin_of_mem_nhds hU
  obtain ⟨r, hr, hzv⟩ := Metric.mem_nhdsWithin_iff.mp (h₀.and (h₁.and h₂))
  refine ⟨ball z r, isOpen_ball, mem_ball_self hr, fun t ht hm => ?_⟩
  have ht' : t ⊆ s ∩ U := fun y hy => ⟨(ht hy).1, (hzv ⟨(ht hy).2, (ht hy).1⟩).1⟩
  have h₃ := area_compare (F := F) (G := A) hk
    ((expands_inj ha).mono (subset_univ t)) (fun x hx y hy => (h x (ht' hx) y (ht' hy)).1)
  have h₄ := area_compare (F := A) (G := F) hk
    ((expands_inj hf).mono (ht'.trans inter_subset_left))
    (fun x hx y hy => (h x (ht' hx) y (ht' hy)).2)
  rw [plane_area, ← he] at h₃ h₄
  obtain ⟨h₅, h₆⟩ := jac_compare (J := J) (c := J z) hk hm (fun y hy => by
    obtain ⟨_, hy₁, hy₂⟩ := hzv ⟨(ht hy).2, (ht hy).1⟩
    exact ⟨hy₁.le, hy₂.le⟩)
  unfold AreaBounds areaMass
  constructor
  · rw [pow_succ, mul_assoc]
    exact h₃.trans (mul_le_mul_right h₅ _)
  · rw [pow_succ', mul_assoc]
    exact h₆.trans (mul_le_mul_right h₄ _)

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x : Euclidean3}

open scoped ENNReal NNReal
variable {s t : Set BasePlane} {F G : BasePlane → Euclidean3} {K : ℝ}

lemma area_partition {J : BasePlane → ℝ} (hs : MeasurableSet s) (hs' : s.Nonempty)
    (hl : ∀ z ∈ s, ∃ U, IsOpen U ∧ z ∈ U ∧
      ∀ t ⊆ s ∩ U, MeasurableSet t → AreaBounds F J K t) :
    ∃ T : ℕ → Set BasePlane, (⋃ n, T n) = s ∧ Pairwise (Function.onFun Disjoint T) ∧
      ∀ n, MeasurableSet (T n) ∧ T n ⊆ s ∧ AreaBounds F J K (T n) := by
  classical
  choose U ho hz hu using fun i : s => hl i.val i.property
  obtain ⟨r, hr, he⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
  have hc : s ⊆ ⋃ i ∈ r, U i := by
    rw [he]
    exact fun z h => mem_iUnion.mpr ⟨⟨z, h⟩, hz ⟨z, h⟩⟩
  have hr' : r.Nonempty := by
    obtain ⟨z, h⟩ := hs'
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hc h)
    exact ⟨i, hi⟩
  obtain ⟨u, hrange⟩ := hr.exists_eq_range hr'
  let V := fun n => s ∩ U (u n)
  have hm (n) : MeasurableSet (V n) := hs.inter (ho _).measurableSet
  refine ⟨disjointed V, ?_, disjoint_disjointed V, fun n => ⟨MeasurableSet.disjointed hm n,
    (disjointed_subset V n).trans inter_subset_left,
    hu _ _ (disjointed_subset V n) (MeasurableSet.disjointed hm n)⟩⟩
  rw [iUnion_disjointed]
  refine Subset.antisymm (iUnion_subset fun n => inter_subset_left) ?_
  intro z h
  obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp (hc h)
  rw [hrange] at hi
  obtain ⟨n, rfl⟩ := hi
  exact mem_iUnion.mpr ⟨n, h, hi'⟩

lemma area_combine {J : BasePlane → ℝ} (hs : MeasurableSet s)
    (hi : InjOn F s) (hc : ContinuousOn F s)
    (hl : ∀ z ∈ s, ∃ U, IsOpen U ∧ z ∈ U ∧
      ∀ t ⊆ s ∩ U, MeasurableSet t → AreaBounds F J K t) : AreaBounds F J K s := by
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h, AreaBounds, areaMass, jacMass]
  obtain ⟨T, he, hd, hT⟩ := area_partition hs h hl
  have hm (n) := (hT n).1
  have ht (n) := (hT n).2.1
  have hd' : Pairwise (Function.onFun Disjoint (fun n => F '' T n)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact disjoint_left.mp (hd hij) hx ((hi (ht j hy) (ht i hx) hyx) ▸ hy)
  have hm' (n) := (hm n).image_of_continuousOn_injOn (hc.mono (ht n)) (hi.mono (ht n))
  have h₁ : areaMass F s = ∑' i, areaMass F (T i) := by
    unfold areaMass
    rw [← he, image_iUnion, measure_iUnion hd' hm']
  have h₂ : jacMass J s = ∑' i, jacMass J (T i) := by
    unfold jacMass
    rw [← he, lintegral_iUnion hm hd]
  unfold AreaBounds
  rw [h₁, h₂, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact ⟨ENNReal.tsum_le_tsum fun n => (hT n).2.2.1,
    ENNReal.tsum_le_tsum fun n => (hT n).2.2.2⟩

lemma squeeze_area {a b : ℝ≥0∞} (h : ∀ t : ℝ, 1 < t → a ≤ ENNReal.ofReal t ^ 3 * b) :
    a ≤ b := by
  have ht := (ENNReal.tendsto_ofReal
    ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Ioi 1))).pow 3))
  have hp := ENNReal.Tendsto.mul_const (b := b) ht (Or.inl (by norm_num))
  simp only [one_pow, ENNReal.ofReal_one, one_mul] at hp
  apply ge_of_tendsto hp
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [ENNReal.ofReal_pow (by exact zero_le_one.trans (show 1 < t from ht).le)]
  exact h t ht

theorem surface_area {J : BasePlane → ℝ} (hs : MeasurableSet s) (hf : ExpandsOn F s)
    (hc : ContinuousOn J s)
    (hd : ∀ z ∈ s, ∃ A : BasePlane →L[ℝ] Euclidean3, ExpandsOn A univ ∧
      HasStrictFDerivAt F A z ∧ J z = jac A) :
    Measure.euclideanHausdorffMeasure 2 (F '' s) = ∫⁻ z in s, ENNReal.ofReal (J z) := by
  have hcont : ContinuousOn F s := by
    intro z hz
    obtain ⟨A, _, h, _⟩ := hd z hz
    exact h.hasFDerivAt.continuousAt.continuousWithinAt
  have hb (K : ℝ) (hk : 1 < K) : AreaBounds F J K s := by
    apply area_combine hs (expands_inj hf) hcont
    intro z hz
    obtain ⟨A, ha, h, he⟩ := hd z hz
    exact area_local hk hf ha hz h he hc
  exact le_antisymm (squeeze_area fun K hk => (hb K hk).1) (squeeze_area fun K hk => (hb K hk).2)

theorem surface_integral {J : BasePlane → ℝ} (hs : MeasurableSet s) (hf : ExpandsOn F s)
    (hF : Measurable F) (hc : Continuous J)
    (hd : ∀ z ∈ s, ∃ A : BasePlane →L[ℝ] Euclidean3, ExpandsOn A univ ∧
      HasStrictFDerivAt F A z ∧ J z = jac A)
    {g : Euclidean3 → ℝ} (hg : Continuous g) :
    (∫ y in F '' s, g y ∂Measure.euclideanHausdorffMeasure 2) =
      ∫ z in s, J z * g (F z) := by
  let w := fun z => ENNReal.ofReal (J z)
  have hw : Measurable w := hc.measurable.ennreal_ofReal
  have he : (Measure.euclideanHausdorffMeasure 2).restrict (F '' s) =
      Measure.map F ((volume.restrict s).withDensity w) := by
    ext B hB
    rw [Measure.restrict_apply hB, Measure.map_apply hF hB,
      withDensity_apply _ (hF hB), Measure.restrict_restrict (hF hB), ← image_preimage_inter]
    exact surface_area ((hF hB).inter hs) (fun x hx y hy => hf x hx.2 y hy.2)
      hc.continuousOn (fun z hz => hd z hz.2)
  rw [he, integral_map_of_stronglyMeasurable hF hg.stronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw (Eventually.of_forall fun _ =>
      ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hs] with z hz
  obtain ⟨A, ha, _, hj⟩ := hd z hz
  rw [smul_eq_mul, show (w z).toReal = J z from ENNReal.toReal_ofReal
    (by rw [hj]; exact (jac_pos ha).le)]

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x : Euclidean3}

variable (e : BasePlane →ₗᵢ[ℝ] Euclidean3) (v : Euclidean3)

def slopeMap (L : BasePlane →L[ℝ] ℝ) : BasePlane →L[ℝ] Euclidean3 :=
  e.toContinuousLinearMap + L.smulRight v

def graphMap (f : BasePlane → ℝ) (y : BasePlane) := e y + f y • v

lemma graph_expands (hv : ∀ y, ⟪e y, v⟫_ℝ = 0) (f : BasePlane → ℝ) :
    ExpandsOn (graphMap e v f) univ := by
  intro y _ z _
  rw [dist_eq_norm, dist_eq_norm, graphMap, graphMap, add_sub_add_comm,
    ← map_sub, ← sub_smul, ← e.norm_map (y - z)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_add_sq_real, real_inner_smul_right, hv, mul_zero, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma slope_inner (hv : ∀ y, ⟪e y, v⟫_ℝ = 0) (hu : ‖v‖ = 1)
    (L : BasePlane →L[ℝ] ℝ) (x y : BasePlane) :
    ⟪slopeMap e v L x, slopeMap e v L y⟫_ℝ = ⟪x, y⟫_ℝ + L x * L y := by
  change ⟪e x + L x • v, e y + L y • v⟫_ℝ = _
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_comm (e y) v,
    hv, hv, real_inner_self_eq_norm_sq, hu, e.inner_map_map]
  ring

def graphNormal (f : BasePlane → ℝ) (y : BasePlane) := v - e (gradient f y)

lemma graph_normal_sq (hv : ∀ y, ⟪e y, v⟫_ℝ = 0) (hu : ‖v‖ = 1)
    (f : BasePlane → ℝ) (x : BasePlane) :
    ‖graphNormal e v f x‖ ^ 2 = 1 + ‖gradient f x‖ ^ 2 := by
  rw [graphNormal, norm_sub_sq_real, real_inner_comm (e _) v, hv, hu, e.norm_map]
  ring

lemma slope_area (hv : ∀ y, ⟪e y, v⟫_ℝ = 0) (hu : ‖v‖ = 1)
    (f : BasePlane → ℝ) (x : BasePlane) :
    ‖graphNormal e v f x‖ = jac (slopeMap e v (fderiv ℝ f x)) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let A := slopeMap e v (fderiv ℝ f x)
  have h : jac A ^ 2 = (Matrix.gram ℝ (fun i => A (b i))).det :=
    A.toLinearMap.normDet_sq_eq_det_gram b
  have hg (i j : Fin 2) : ⟪A (b i), A (b j)⟫_ℝ =
      (if i = j then 1 else 0) + ⟪gradient f x, b i⟫_ℝ * ⟪gradient f x, b j⟫_ℝ := by
    rw [show A = slopeMap e v (fderiv ℝ f x) from rfl, slope_inner e v hv hu,
      b.inner_eq_ite, inner_gradient_left, inner_gradient_left]
  apply (sq_eq_sq₀ (norm_nonneg _) A.toLinearMap.normDet_nonneg).mp
  rw [graph_normal_sq e v hv hu, ← b.sum_sq_inner_left, Fin.sum_univ_two]
  change _ = jac A ^ 2
  rw [h, Matrix.det_fin_two]
  simp only [Matrix.gram_apply, hg, ↓reduceIte, Fin.zero_ne_one, show (1 : Fin 2) ≠ 0 by decide]
  ring

lemma graph_deriv {f : BasePlane → ℝ} (hf : ContDiff ℝ ∞ f) (y : BasePlane) :
    HasFDerivAt (graphMap e v f) (slopeMap e v (fderiv ℝ f y)) y :=
  e.toContinuousLinearMap.hasFDerivAt.add
    (((hf.differentiable (by simp) y).hasFDerivAt).smul_const v)

lemma graph_smooth {f : BasePlane → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (graphMap e v f) :=
  e.toContinuousLinearMap.contDiff.add (hf.smul contDiff_const)

theorem graph_area (hv : ∀ y, ⟪e y, v⟫_ℝ = 0) (hu : ‖v‖ = 1)
    {f : BasePlane → ℝ} (hf : ContDiff ℝ ∞ f) {s : Set BasePlane} (hs : MeasurableSet s)
    {g : Euclidean3 → ℝ} (hg : Continuous g) :
    (∫ y in graphMap e v f '' s, g y ∂Measure.euclideanHausdorffMeasure 2) =
      ∫ z in s, ‖graphNormal e v f z‖ * g (graphMap e v f z) := by
  have hc : Continuous (fun z => ‖graphNormal e v f z‖) := by
    have h : Continuous (gradient f) := (InnerProductSpace.toDual ℝ BasePlane).symm.continuous.comp
      (hf.fderiv_right (m := ∞) (by simp)).continuous
    exact (continuous_const.sub (e.continuous.comp h)).norm
  apply surface_integral hs (fun y _ z _ => graph_expands e v hv f y (mem_univ _) z (mem_univ _))
    (graph_smooth e v hf).continuous.measurable hc _ hg
  intro z _
  refine ⟨slopeMap e v (fderiv ℝ f z), graph_expands e v hv (fderiv ℝ f z), ?_,
    slope_area e v hv hu f z⟩
  rw [← (graph_deriv e v hf z).fderiv]
  exact (graph_smooth e v hf).hasStrictFDerivAt (by simp)

lemma graph_orthogonal (hv : ∀ y, ⟪e y, v⟫_ℝ = 0) (hu : ‖v‖ = 1)
    (f : BasePlane → ℝ) (x y : BasePlane) :
    ⟪graphNormal e v f x, slopeMap e v (fderiv ℝ f x) y⟫_ℝ = 0 := by
  change ⟪v - e (gradient f x), e y + fderiv ℝ f x y • v⟫_ℝ = 0
  rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm (e y) v, hv, hv, e.inner_map_map, inner_gradient_left,
    real_inner_self_eq_norm_sq, hu]
  ring

lemma graph_unit_component (hv : ∀ y, ⟪e y, v⟫_ℝ = 0) (hu : ‖v‖ = 1)
    (f : BasePlane → ℝ) (x : BasePlane) :
    ‖graphNormal e v f x‖ * ⟪v, NormedSpace.normalize (graphNormal e v f x)⟫_ℝ = 1 := by
  rw [← real_inner_smul_right, NormedSpace.norm_smul_normalize, graphNormal, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm (e _) v, hv, hu]
  norm_num

lemma graph_flux (hv : ∀ y, ⟪e y, v⟫_ℝ = 0) (hu : ‖v‖ = 1)
    {f : BasePlane → ℝ} (hf : ContDiff ℝ ∞ f) {s : Set BasePlane} (hs : MeasurableSet s)
    {n : Euclidean3 → ℝ} (hn : Continuous n) (q : smoothTests)
    (he : ∀ z ∈ s, q.val (graphMap e v f z) ≠ 0 →
      n (graphMap e v f z) = ⟪v, NormedSpace.normalize (graphNormal e v f z)⟫_ℝ) :
    (∫ y in graphMap e v f '' s, n y * q.val y ∂Measure.euclideanHausdorffMeasure 2) =
      ∫ z in s, q.val (graphMap e v f z) := by
  rw [graph_area e v hv hu hf hs (show Continuous (fun y => n y * q.val y)
    from hn.mul (test_smooth q).continuous)]
  apply setIntegral_congr_fun hs
  intro z hz
  dsimp only
  by_cases h : q.val (graphMap e v f z) = 0
  · simp [h]
  · rw [he z hz h, ← mul_assoc, graph_unit_component e v hv hu, one_mul]

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x : Euclidean3}

structure AxialFrame (v : Euclidean3) where
  e : BasePlane →ₗᵢ[ℝ] Euclidean3
  unit : ‖v‖ = 1
  orth : ∀ y, ⟪e y, v⟫_ℝ = 0
  X : Euclidean3 ≃L[ℝ] BasePlane × ℝ
  coord : ∀ z, X.symm z = e z.1 + z.2 • v
  volume_map : MeasurePreserving X.symm volume volume

variable {v : Euclidean3}

lemma line_compact (q : smoothTests) (hq : HasCompactSupport q.val) (hv : ‖v‖ = 1)
    (x : Euclidean3) : HasCompactSupport (fun t : ℝ => q.val (x + t • v)) := by
  obtain ⟨M, hm⟩ := hq.isBounded.exists_norm_le
  refine (isCompact_closedBall (0 : ℝ) (M + ‖x‖)).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal ?_ isClosed_closedBall)
  intro t ht
  have h := norm_sub_le (x + t • v) x
  rw [add_sub_cancel_left, norm_smul, hv, mul_one] at h
  rw [mem_closedBall, dist_zero_right]
  exact h.trans (add_le_add_left (hm _ (subset_closure ht)) _)

lemma line_integral (q : smoothTests) (hq : HasCompactSupport q.val) (hv : ‖v‖ = 1)
    (x : Euclidean3) (a : ℝ) :
    (∫ t in Iio a, (partialTest q v).val (x + t • v)) = q.val (x + a • v) := by
  let l := fun t : ℝ => x + t • v
  have h : ContDiff ℝ 1 l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hc := ((test_smooth q).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).comp h
  rw [← integral_Iic_eq_integral_Iio]
  refine Eq.trans ?_ (HasCompactSupport.integral_Iic_deriv_eq hc (line_compact q hq hv x) a)
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  have hl : HasDerivAt l v t := by
    simpa [l] using ((hasDerivAt_id' t).smul_const v).const_add x
  exact (((test_smooth q).differentiable (by simp) (l t)).hasFDerivAt.comp_hasDerivAt
    t hl).deriv.symm

def Below (A : AxialFrame v) (f : BasePlane → ℝ) (Ω U : Set Euclidean3) :=
  ∀ y ∈ U, y ∈ Ω ↔ (A.X y).2 < f (A.X y).1

lemma subgraph_integral (hd : IsSmoothBoundedDomain Ω) (A : AxialFrame v)
    {f : BasePlane → ℝ} (hb : Below A f Ω U) (q : smoothTests) (hq : HasCompactSupport q.val)
    (hs : tsupport q.val ⊆ U) :
    (∫ y in Ω, (partialTest q v).val y) = ∫ z, q.val (graphMap A.e v f z) := by
  let g := Ω.indicator (partialTest q v).val
  have hI : Integrable g := (integrable_indicator_iff hd.1.measurableSet).mpr
    (int_bounded (test_smooth _).continuous hd.2.2.1)
  have he := A.X.symm.toHomeomorph.measurableEmbedding
  have hi : Integrable (g ∘ A.X.symm) (volume.prod volume) :=
    (A.volume_map.integrable_comp_emb he).mpr hI
  rw [← integral_indicator hd.1.measurableSet, ← A.volume_map.integral_comp he]
  refine (integral_prod _ hi).trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
  refine Eq.trans ?_ (line_integral q hq A.unit (A.e z) (f z))
  rw [← integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  change Ω.indicator (partialTest q v).val (A.X.symm (z, t)) =
    (Iio (f z)).indicator (fun t => (partialTest q v).val (A.e z + t • v)) t
  by_cases hit : A.X.symm (z, t) ∈ U
  · have h := hb _ hit
    rw [A.X.apply_symm_apply] at h
    by_cases ht : t < f z
    · rw [indicator_of_mem (h.mpr ht), indicator_of_mem (show t ∈ Iio (f z) from ht), A.coord]
    · rw [indicator_of_notMem (mt h.mp ht), indicator_of_notMem (show t ∉ Iio (f z) from ht)]
  · have hz : (partialTest q v).val (A.X.symm (z, t)) = 0 :=
      image_eq_zero_of_notMem_tsupport (mt (fun h => hs (tsupport_fderiv_apply_subset ℝ v h)) hit)
    rw [A.coord] at hz ⊢
    simp [indicator, hz]

def height (A : AxialFrame v) (f : BasePlane → ℝ) (y : Euclidean3) :=
  (A.X y).2 - f (A.X y).1

lemma height_smooth (A : AxialFrame v) {f : BasePlane → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (height A f) :=
  A.X.contDiff.snd.sub (hf.comp A.X.contDiff.fst)

lemma height_gradient (A : AxialFrame v) {f : BasePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (y : Euclidean3) : gradient (height A f) y = graphNormal A.e v f (A.X y).1 := by
  apply ext_inner_right ℝ
  intro w
  let p := (ContinuousLinearMap.fst ℝ BasePlane ℝ).comp A.X.toContinuousLinearMap
  let t := (ContinuousLinearMap.snd ℝ BasePlane ℝ).comp A.X.toContinuousLinearMap
  have hD := ((hf.differentiable (by simp) (p y)).hasFDerivAt.comp y p.hasFDerivAt)
  have h : HasFDerivAt (height A f) (t - (fderiv ℝ f (p y)).comp p) y :=
    t.hasFDerivAt.sub hD
  rw [inner_gradient_left, h.fderiv, sub_apply, ContinuousLinearMap.comp_apply]
  have he : w = A.e (p w) + t w • v := (A.X.symm_apply_apply w).symm.trans (A.coord _)
  conv_rhs => rw [he]
  rw [graphNormal, inner_sub_left, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm (A.e _) v, A.orth, A.orth, real_inner_self_eq_norm_sq,
    A.unit, A.e.inner_map_map, inner_gradient_left]
  simp [p, t]

lemma graph_coords (A : AxialFrame v) (f : BasePlane → ℝ) (z : BasePlane) :
    A.X (graphMap A.e v f z) = (z, f z) := by
  rw [show graphMap A.e v f z = A.X.symm (z, f z) from (A.coord (z, f z)).symm,
    A.X.apply_symm_apply]

lemma height_defines (A : AxialFrame v) {f : BasePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (ho : IsOpen U) (hb : Below A f Ω U) (hx : x ∈ U) (hz : height A f x = 0) :
    LocalDefiningFunction Ω x U (height A f) := by
  refine ⟨ho, hx, (height_smooth A hf).contDiffOn, hz, ?_, ?_⟩
  · rw [height_gradient A hf]
    intro h
    have he := graph_normal_sq A.e v A.orth A.unit f (A.X x).1
    rw [h, norm_zero] at he
    nlinarith [sq_nonneg ‖gradient f (A.X x).1‖]
  · ext y
    simp only [mem_inter_iff, mem_ofPred_eq, height, sub_neg]
    exact ⟨fun h => ⟨h.2, (hb y h.2).mp h.1⟩, fun h => ⟨(hb y h.1).mpr h.2, h.1⟩⟩

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x : Euclidean3}

variable {v : Euclidean3}

abbrev FrameSpace := WithLp 2 (BasePlane × ℝ)

lemma rotate_axis (hv : ‖v‖ = 1) :
    ∃ R : FrameSpace ≃ₗᵢ[ℝ] Euclidean3, R (WithLp.toLp 2 (0, 1)) = v := by
  have he : Module.finrank ℝ FrameSpace = Module.finrank ℝ Euclidean3 := by
    rw [(WithLp.linearEquiv 2 ℝ (BasePlane × ℝ)).finrank_eq, Module.finrank_prod,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, Module.finrank_self]
  let R := (stdOrthonormalBasis ℝ FrameSpace).equiv (stdOrthonormalBasis ℝ Euclidean3)
    (finCongr he)
  let u := R (WithLp.toLp 2 (0, 1))
  have hu : ‖u‖ = ‖v‖ := by
    rw [hv, show u = R (WithLp.toLp 2 (0, 1)) from rfl, R.norm_map, WithLp.prod_norm_eq_of_L2]
    simp
  exact ⟨R.trans (ℝ ∙ (u - v))ᗮ.reflection, Submodule.reflection_sub hu⟩

lemma frame_exists (hv : ‖v‖ = 1) : Nonempty (AxialFrame v) := by
  obtain ⟨R, hr⟩ := rotate_axis hv
  let P := WithLp.prodContinuousLinearEquiv 2 ℝ BasePlane ℝ
  let X := R.symm.toContinuousLinearEquiv.trans P
  let L := (R.toLinearEquiv.toLinearMap.comp P.symm.toLinearEquiv.toLinearMap).comp
    (LinearMap.inl ℝ BasePlane ℝ)
  have hm (x) : ‖L x‖ = ‖x‖ := by
    change ‖R (WithLp.toLp 2 (x, 0))‖ = _
    rw [R.norm_map, WithLp.prod_norm_eq_of_L2]
    simp
  let e : BasePlane →ₗᵢ[ℝ] Euclidean3 := ⟨L, hm⟩
  refine ⟨⟨e, hv, ?_, X, ?_, R.measurePreserving.comp (WithLp.volume_preserving_toLp _ _)⟩⟩
  · intro y
    change ⟪R (WithLp.toLp 2 (y, 0)), v⟫_ℝ = 0
    rw [← hr, R.inner_map_map, WithLp.prod_inner_apply]
    simp
  · rintro ⟨y, t⟩
    change R (WithLp.toLp 2 (y, t)) = R (WithLp.toLp 2 (y, 0)) + t • v
    rw [← hr, ← map_smul, ← map_add]
    congr 1
    apply (WithLp.linearEquiv 2 ℝ (BasePlane × ℝ)).injective
    rw [map_add, map_smul]
    change (y, t) = (y, (0 : ℝ)) + t • ((0 : BasePlane), (1 : ℝ))
    simp

lemma graph_frontier (hd : IsSmoothBoundedDomain Ω) (A : AxialFrame v)
    {f : BasePlane → ℝ} (hf : ContDiff ℝ ∞ f) (ho : IsOpen U) (hb : Below A f Ω U)
    (hx : x ∈ U) : x ∈ frontier Ω ↔ x ∈ range (graphMap A.e v f) := by
  rw [hd.1.frontier_eq]
  constructor
  · rintro ⟨hc, hn⟩
    have hl : f (A.X x).1 ≤ (A.X x).2 := le_of_not_gt (mt (hb x hx).mpr hn)
    have he : height A f x ≤ 0 := by
      by_contra! h
      have he' := (height_smooth A hf).continuous.continuousAt.eventually (lt_mem_nhds h)
      obtain ⟨z, hz, hzU, hpos⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually
        ((eventually_mem_set.mpr (ho.mem_nhds hx)).and he')).exists
      exact (sub_neg.mpr ((hb z hzU).mp hz)).not_ge hpos.le
    have heq := le_antisymm (sub_nonpos.mp he) hl
    refine ⟨(A.X x).1, A.X.injective ?_⟩
    rw [graph_coords, ← heq]
  · rintro ⟨z, rfl⟩
    have ht : Tendsto (fun t : ℝ => A.X.symm (z, t)) (𝓝[<] (f z))
        (𝓝 (graphMap A.e v f z)) := by
      rw [show graphMap A.e v f z = A.X.symm (z, f z) from (A.coord (z, f z)).symm]
      exact (A.X.symm.continuous.comp (continuous_const.prodMk continuous_id)).continuousWithinAt
    refine ⟨mem_closure_of_tendsto ht ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin, ht.eventually (eventually_mem_set.mpr
        (ho.mem_nhds hx))] with t ht hu
      exact (hb _ hu).mpr (by rw [A.X.apply_symm_apply]; exact ht)
    · rw [hb _ hx, graph_coords]
      exact lt_irrefl _

def DirectionalFlux (Ω U : Set Euclidean3) (v : Euclidean3) :=
  ∀ n : Euclidean3 → ℝ, Continuous n → NormalData Ω n (coordTest v).val →
    ∀ q : smoothTests, tsupport q.val ⊆ U →
      (∫ y in Ω, (partialTest q v).val y) =
        ∫ y in frontier Ω, n y * q.val y ∂Measure.euclideanHausdorffMeasure 2

lemma graph_direction (hd : IsSmoothBoundedDomain Ω) (A : AxialFrame v)
    {f : BasePlane → ℝ} (hf : ContDiff ℝ ∞ f) (ho : IsOpen U) (hu : Bornology.IsBounded U)
    (hb : Below A f Ω U) : DirectionalFlux Ω U v := by
  intro n hn hN q hs
  have hq : HasCompactSupport q.val := hu.isCompact_closure.of_isClosed_subset
    (isClosed_tsupport _) (hs.trans subset_closure)
  let G := graphMap A.e v f
  have hg : Continuous G := (graph_smooth A.e v hf).continuous
  have hm : MeasurableSet (range G) := by
    rw [← image_univ]
    exact MeasurableSet.univ.image_of_continuousOn_injOn hg.continuousOn
      (expands_inj (graph_expands A.e v A.orth f))
  have he : (∫ y in frontier Ω, n y * q.val y ∂Measure.euclideanHausdorffMeasure 2) =
      ∫ y in range G, n y * q.val y ∂Measure.euclideanHausdorffMeasure 2 := by
    rw [← integral_indicator isClosed_frontier.measurableSet, ← integral_indicator hm]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ U
    · have h : y ∈ frontier Ω ↔ y ∈ range G := graph_frontier hd A hf ho hb hy
      by_cases ht : y ∈ frontier Ω
      · rw [indicator_of_mem ht, indicator_of_mem (h.mp ht)]
      · rw [indicator_of_notMem ht, indicator_of_notMem (mt h.mpr ht)]
    · simp [indicator, image_eq_zero_of_notMem_tsupport (mt (@hs y) hy)]
  rw [subgraph_integral hd A hb q hq hs, he, ← image_univ]
  unfold G
  rw [graph_flux A.e v A.orth A.unit hf MeasurableSet.univ hn q, setIntegral_univ]
  intro z _ hz
  have hy : graphMap A.e v f z ∈ U := hs (subset_tsupport _ hz)
  have hr := height_defines A hf ho hb hy (by rw [height, graph_coords]; exact sub_self _)
  have hx := (graph_frontier hd A hf ho hb hy).mpr (mem_range_self z)
  have h := normal_coord hN hx hr
  rw [height_gradient A hf, graph_coords] at h
  exact h.symm

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x : Euclidean3}

variable {v : Euclidean3} {ρ : Euclidean3 → ℝ}

lemma smooth_local_plane {z : BasePlane} {S : Set BasePlane} {g : BasePlane → ℝ}
    (hs : S ∈ 𝓝 z) (ho : IsOpen S) (hg : ContDiffOn ℝ ∞ g S) :
    ∃ f, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 z] g := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hs
  let b : ContDiffBump z := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun y => b y * g y, contDiff_iff_contDiffAt.mpr fun y => ?_, ?_⟩
  · by_cases hy : y ∈ tsupport (⇑b)
    · rw [b.tsupport_eq] at hy
      have he := closedBall_subset_ball (show b.rOut < r by change r / 2 < r; linarith) hy
      exact b.contDiff.contDiffAt.mul (hg.contDiffAt (ho.mem_nhds (hb he)))
    · have he : (fun w => b w * g w) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with w hw
        simp [hw]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · filter_upwards [closedBall_mem_nhds z b.rIn_pos] with w hw
    rw [b.one_of_mem_closedBall hw, one_mul]

lemma tilt_patch (hr : LocalDefiningFunction Ω x U ρ)
    (w : Euclidean3) (hw : fderiv ℝ ρ x w = 1) :
    ∃ e : OpenPartialHomeomorph Euclidean3 Euclidean3, x ∈ e.source ∧ e x = 0 ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧ ∀ y,
        e y = y - x + (ρ y - fderiv ℝ ρ x (y - x)) • w ∧ fderiv ℝ ρ x (e y) = ρ y := by
  let D := fderiv ℝ ρ x
  let F := fun y => y - x + (ρ y - D (y - x)) • w
  have hs : ContDiffOn ℝ ∞ F U := by
    have ht : ContDiffOn ℝ ∞ (fun y => y - x) U := contDiffOn_id.sub contDiffOn_const
    exact ht.add ((hr.2.2.1.sub (D.contDiff.comp_contDiffOn ht)).smul contDiffOn_const)
  have ht : HasFDerivAt (fun y => y - x) (ContinuousLinearMap.id ℝ Euclidean3) x :=
    (hasFDerivAt_id _).sub_const x
  have hρ : HasFDerivAt ρ D x :=
    ((hr.2.2.1.contDiffAt (hr.1.mem_nhds hr.2.1)).differentiableAt (by simp)).hasFDerivAt
  have hD : HasFDerivAt (fun y => D (y - x)) D x := D.hasFDerivAt.comp x ht
  have hd0 : HasFDerivAt (fun y => ρ y - D (y - x)) (0 : Euclidean3 →L[ℝ] ℝ) x := by
    simpa only [sub_self] using! hρ.sub hD
  have hd : HasFDerivAt F (ContinuousLinearMap.id ℝ Euclidean3) x := by
    simpa [F, Pi.add_def] using ht.add (hd0.smul_const w)
  have hz : F x = 0 := by simp [F, hr.2.2.2.1]
  obtain ⟨e, _, _, he, hx, _, _, hi⟩ := inverse_patch hr.1 hr.2.1 hs hz hd
  refine ⟨e, hx, by rw [he, hz], hi, fun y => ?_⟩
  rw [he]
  exact ⟨rfl, by simp [F, D, hw]⟩

lemma axis_base (A : AxialFrame v) : (A.X v).1 = 0 := by
  have h : A.X v = (0, 1) := by
    apply A.X.symm.injective
    rw [A.X.symm_apply_apply, A.coord]
    simp
  rw [h]

lemma base_coord (A : AxialFrame v) (z : BasePlane) : (A.X (A.e z)).1 = z := by
  have h : A.X (A.e z) = (z, 0) := by
    apply A.X.symm.injective
    rw [A.X.symm_apply_apply, A.coord]
    simp
  rw [h]

lemma graph_root (A : AxialFrame v) (hr : LocalDefiningFunction Ω x U ρ)
    (hv : 0 < fderiv ℝ ρ x v) :
    ∃ f : BasePlane → ℝ, ContDiff ℝ ∞ f ∧ f (A.X x).1 = (A.X x).2 ∧
      ∀ᶠ z in 𝓝 (A.X x).1, ρ (graphMap A.e v f z) = 0 := by
  let D := fderiv ℝ ρ x
  let w := (D v)⁻¹ • v
  have hw : D w = 1 := by rw [show w = (D v)⁻¹ • v from rfl, map_smul, smul_eq_mul,
    inv_mul_cancel₀ hv.ne']
  obtain ⟨e, hx, he, hi, h⟩ := tilt_patch hr w hw
  have hw' : (A.X w).1 = 0 := by simp [w, map_smul, axis_base A]
  let z₀ := (A.X x).1
  let B := fun z : BasePlane => A.X.symm (z, (A.X x).2) - x
  let P := fun z => B z - D (B z) • w
  have hp : ContDiff ℝ ∞ P := by
    have hc : ContDiff ℝ ∞ B :=
      (A.X.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).sub contDiff_const
    exact hc.sub ((D.contDiff.comp hc).smul contDiff_const)
  have h0 : B z₀ = 0 := by
    change A.X.symm (A.X x) - x = 0
    rw [A.X.symm_apply_apply, sub_self]
  have hp0 : P z₀ = e x := by simp [P, h0, he]
  let S := P ⁻¹' e.target
  have ho : IsOpen S := e.open_target.preimage hp.continuous
  have hs : z₀ ∈ S := by
    change P z₀ ∈ e.target
    rw [hp0]
    exact e.map_source hx
  let g := fun z => (A.X (e.symm (P z))).2
  have hg : ContDiffOn ℝ ∞ g S :=
    (A.X.contDiff.comp_contDiffOn (hi.comp hp.contDiffOn (fun _ h => h))).snd
  obtain ⟨f, hf, hfg⟩ := smooth_local_plane (ho.mem_nhds hs) ho hg
  refine ⟨f, hf, ?_, ?_⟩
  · change f z₀ = _
    rw [hfg.eq_of_nhds]
    simp [g, hp0, e.left_inv hx]
  filter_upwards [hfg, ho.mem_nhds hs] with z hz hzS
  let y := e.symm (P z)
  have hy : e y = P z := e.right_inv hzS
  have hy0 : ρ y = 0 := by
    rw [← (h y).2, hy]
    change D (P z) = 0
    simp [P, hw]
  have hy1 : (A.X y).1 = z := by
    have heq := congrArg (fun a => (A.X a).1) hy
    rw [(h y).1] at heq
    simp [P, B, map_smul, hw'] at heq
    exact heq
  have hgraph : graphMap A.e v f z = y := by
    apply A.X.injective
    rw [graph_coords, hz]
    exact Prod.ext hy1.symm rfl
  rw [hgraph, hy0]

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x : Euclidean3}

variable {v : Euclidean3} {ρ : Euclidean3 → ℝ}

lemma vertical_order (hr : LocalDefiningFunction Ω x U ρ)
    (hv : 0 < fderiv ℝ ρ x v) (A : AxialFrame v) :
    ∃ B, IsOpen B ∧ x ∈ B ∧ B ⊆ U ∧ ∀ z : BasePlane, ∀ t s : ℝ,
      A.X.symm (z, t) ∈ B → A.X.symm (z, s) ∈ B →
        (ρ (A.X.symm (z, t)) < ρ (A.X.symm (z, s)) ↔ t < s) := by
  have hc := (hr.2.2.1.continuousOn_fderiv_of_isOpen hr.1 (by simp)).continuousAt
    (hr.1.mem_nhds hr.2.1)
  have he : ∀ᶠ y in 𝓝 x, 0 < fderiv ℝ ρ y v :=
    (hc.clm_apply continuousAt_const).eventually (lt_mem_nhds hv)
  obtain ⟨r, hpos, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (hr.1.mem_nhds hr.2.1) he)
  refine ⟨ball x r, isOpen_ball, mem_ball_self hpos, fun _ h => (hb h).1, fun z => ?_⟩
  let l := fun t : ℝ => A.e z + t • v
  let S := l ⁻¹' ball x r
  have hconv : Convex ℝ S := by
    intro a ha b hb u w hu hw huw
    have h := convex_ball x r (show l a ∈ ball x r from ha)
      (show l b ∈ ball x r from hb) hu hw huw
    change l (u * a + w * b) ∈ ball x r
    have ht : l (u * a + w * b) = u • l a + w • l b := by
      simp only [l, smul_add, ← mul_smul, add_smul]
      rw [add_add_add_comm, ← add_smul u w, huw, one_smul]
    rwa [ht]
  have hD (t) (ht : t ∈ S) : HasDerivAt (ρ ∘ l) (fderiv ℝ ρ (l t) v) t := by
    have ht' := (hr.2.2.1.contDiffAt (hr.1.mem_nhds (hb ht).1)).differentiableAt (by simp)
    apply ht'.hasFDerivAt.comp_hasDerivAt
    simpa [l] using ((hasDerivAt_id' t).smul_const v).const_add (A.e z)
  have hm : StrictMonoOn (ρ ∘ l) S := by
    apply strictMonoOn_of_deriv_pos hconv (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [(hD t (interior_subset ht)).deriv]
    exact (hb (show t ∈ S from interior_subset ht)).2
  intro t s ht hs
  rw [A.coord] at ht hs
  rw [A.coord, A.coord]
  exact hm.lt_iff_lt (show t ∈ S from ht) (show s ∈ S from hs)

lemma subgraph_patch (hr : LocalDefiningFunction Ω x U ρ)
    (hv : 0 < fderiv ℝ ρ x v) (A : AxialFrame v) :
    ∃ W f, IsOpen W ∧ x ∈ W ∧ Bornology.IsBounded W ∧ ContDiff ℝ ∞ f ∧ Below A f Ω W := by
  obtain ⟨f, hf, hfx, hzero⟩ := graph_root A hr hv
  obtain ⟨B, ho, hx, hs, hm⟩ := vertical_order hr hv A
  let G := graphMap A.e v f
  have he : G (A.X x).1 = x := by
    apply A.X.injective
    rw [show G = graphMap A.e v f from rfl, graph_coords, hfx]
  have ht : Tendsto (fun y => (A.X y).1) (𝓝 x) (𝓝 (A.X x).1) :=
    A.X.continuous.fst.continuousAt
  have ht' : Tendsto G (𝓝 (A.X x).1) (𝓝 x) := by
    have hh : Continuous G := (graph_smooth A.e v hf).continuous
    have hg : Tendsto G (𝓝 (A.X x).1) (𝓝 (G (A.X x).1)) := hh.continuousAt
    rwa [he] at hg
  have h₁ := (ht'.comp ht).eventually (eventually_mem_set.mpr (ho.mem_nhds hx))
  have h₂ := ht.eventually hzero
  obtain ⟨r, hpos, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx) (h₁.and h₂))
  refine ⟨ball x r, f, isOpen_ball, mem_ball_self hpos, isBounded_ball, hf, fun y hy => ?_⟩
  obtain ⟨h, hg, hz⟩ := hb hy
  have heq : A.X.symm ((A.X y).1, f (A.X y).1) = G (A.X y).1 := A.coord _
  have hy' : A.X.symm ((A.X y).1, (A.X y).2) = y := A.X.symm_apply_apply y
  have hiff := hm (A.X y).1 (A.X y).2 (f (A.X y).1) (by rw [hy']; exact h)
    (by rw [heq]; exact hg)
  rw [hy', heq, show ρ (G (A.X y).1) = 0 from hz] at hiff
  exact (domain_iff hr (hs h)).trans hiff

lemma transverse_flux (hd : IsSmoothBoundedDomain Ω) (hr : LocalDefiningFunction Ω x U ρ)
    (hv : 0 < fderiv ℝ ρ x v) (hu : ‖v‖ = 1) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ DirectionalFlux Ω W v := by
  obtain ⟨A⟩ := frame_exists hu
  obtain ⟨W, f, ho, hx, hb, hf, h⟩ := subgraph_patch hr hv A
  exact ⟨W, ho, hx, graph_direction hd A hf ho hb h⟩

lemma flux_smul (hd : IsSmoothBoundedDomain Ω) (h : DirectionalFlux Ω U v) (a : ℝ) :
    DirectionalFlux Ω U (a • v) := by
  obtain ⟨m, hm, hM⟩ := normal_representative hd (coordTest v)
  intro n _ hn q hq
  have he : EqOn (fun y => n y * q.val y) (fun y => a * (m y * q.val y)) (frontier Ω) := by
    intro y hy
    obtain ⟨W, r, hr⟩ := hd.2.2.2 y hy
    dsimp only
    rw [← normal_coord hn hy hr, ← normal_coord hM hy hr, real_inner_smul_left, mul_assoc]
  rw [setIntegral_congr_fun isClosed_frontier.measurableSet he, integral_const_mul,
    ← h m hm.continuous hM q hq, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by
    simp only [partial_eq, map_smul, smul_eq_mul])

lemma flux_transverse (hd : IsSmoothBoundedDomain Ω) (hr : LocalDefiningFunction Ω x U ρ)
    (hv : 0 < fderiv ℝ ρ x v) : ∃ W, IsOpen W ∧ x ∈ W ∧ DirectionalFlux Ω W v := by
  have hn : v ≠ 0 := by
    rintro rfl
    simp at hv
  have hp : 0 < fderiv ℝ ρ x (NormedSpace.normalize v) := by
    rw [NormedSpace.normalize, map_smul, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn)) hv
  obtain ⟨W, ho, hx, h⟩ := transverse_flux hd hr hp (NormedSpace.norm_normalize hn)
  exact ⟨W, ho, hx, by simpa using flux_smul hd h ‖v‖⟩

lemma flux_mono (h : DirectionalFlux Ω U v) (hs : V ⊆ U) : DirectionalFlux Ω V v :=
  fun n hn hN q hq => h n hn hN q (hq.trans hs)

lemma tilt_positive (hr : LocalDefiningFunction Ω x U ρ) (w : Euclidean3) :
    ∃ a : ℝ, 0 < fderiv ℝ ρ x (w + a • gradient ρ x) := by
  have hp : 0 < fderiv ℝ ρ x (gradient ρ x) := by
    rw [← inner_gradient_left, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hr.2.2.2.2.1)
  refine ⟨(1 - fderiv ℝ ρ x w) / fderiv ℝ ρ x (gradient ρ x), ?_⟩
  rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hp.ne']
  linarith

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x : Euclidean3}

variable {v w : Euclidean3}

lemma flux_add (hd : IsSmoothBoundedDomain Ω) (hv : DirectionalFlux Ω U v)
    (hw : DirectionalFlux Ω U w) : DirectionalFlux Ω U (v + w) := by
  obtain ⟨p, hp, hP⟩ := normal_representative hd (coordTest v)
  obtain ⟨r, hr, hR⟩ := normal_representative hd (coordTest w)
  intro n _ hn q hq
  have he : EqOn (fun y => n y * q.val y)
      (fun y => p y * q.val y + r y * q.val y) (frontier Ω) := by
    intro y hy
    obtain ⟨W, f, hf⟩ := hd.2.2.2 y hy
    dsimp only
    rw [← normal_coord hn hy hf, ← normal_coord hP hy hf, ← normal_coord hR hy hf,
      inner_add_left, add_mul]
  have hd' (y) : (partialTest q (v + w)).val y =
      (partialTest q v).val y + (partialTest q w).val y := map_add _ _ _
  have hi (z) : IntegrableOn (partialTest q z).val Ω :=
    int_bounded (test_smooth _).continuous hd.2.2.1
  have hb {f : Euclidean3 → ℝ} (hf : ContDiff ℝ ∞ f) :
      IntegrableOn (fun y => f y * q.val y) (frontier Ω) surfaceMeasure :=
    boundary_integrable hd (hf.continuous.mul (test_smooth q).continuous)
  simp_rw [hd']
  rw [integral_add (hi v) (hi w), hv p hp.continuous hP q hq, hw r hr.continuous hR q hq,
    setIntegral_congr_fun isClosed_frontier.measurableSet he, area_scale_integral,
    area_scale_integral, area_scale_integral, integral_add (hb hp) (hb hr), mul_add]

lemma any_direction_patch (hd : IsSmoothBoundedDomain Ω) (hx : x ∈ frontier Ω)
    (v : Euclidean3) : ∃ W, IsOpen W ∧ x ∈ W ∧ DirectionalFlux Ω W v := by
  obtain ⟨U, f, hf⟩ := hd.2.2.2 x hx
  have hg : 0 < fderiv ℝ f x (gradient f x) := by
    rw [← inner_gradient_left, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hf.2.2.2.2.1)
  obtain ⟨a, ha⟩ := tilt_positive hf v
  obtain ⟨B, ho, hb, h⟩ := flux_transverse hd hf hg
  obtain ⟨C, hc, hxc, h'⟩ := flux_transverse hd hf ha
  have H := flux_add hd (flux_mono h' (show C ∩ B ⊆ C from inter_subset_left))
    (flux_smul hd (flux_mono h inter_subset_right) (-a))
  exact ⟨C ∩ B, hc.inter ho, ⟨hxc, hb⟩, by simpa [neg_smul] using H⟩

lemma flux_sum (hd : IsSmoothBoundedDomain Ω) {ι : Type} (s : Finset ι) (f : ι → Euclidean3)
    (hf : ∀ i, DirectionalFlux Ω U (f i)) (hz : DirectionalFlux Ω U 0) :
    DirectionalFlux Ω U (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact flux_add hd (hf a) ih

theorem patch_flux (hd : IsSmoothBoundedDomain Ω) : PatchFlux Ω := by
  classical
  intro y hy
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  choose W ho hw h using fun i => any_direction_patch hd hy (b i)
  let S := ⋂ i, W i
  have hb (i) : DirectionalFlux Ω S (b i) := flux_mono (h i) (iInter_subset W i)
  have hz : DirectionalFlux Ω S 0 := by simpa using flux_smul hd (hb 0) 0
  refine ⟨S, isOpen_iInter_of_finite ho, mem_iInter.mpr hw, fun v => ?_⟩
  have hv := flux_sum hd Finset.univ (fun i => b.repr v i • b i)
    (fun i => flux_smul hd (hb i) _) hz
  rw [b.sum_repr] at hv
  exact hv

theorem green_formula (hd : IsSmoothBoundedDomain Ω) : GreenFormula hd :=
  green_of_patch hd (patch_flux hd)

theorem reduction_regular
    (hr : ∀ Ω : Set Euclidean3, ∀ hd : IsSmoothBoundedDomain Ω, WeakRegularity hd) :
    type_of% @OMA.S_mo_412149.main :=
  reduction_regular_green fun A hd => ⟨hr A hd, green_formula hd⟩

theorem reduction_bootstrap
    (hr : ∀ Ω : Set Euclidean3, ∀ hd : IsSmoothBoundedDomain Ω, BoundaryBootstrap hd) :
    type_of% @OMA.S_mo_412149.main :=
  reduction_patch fun A hd => ⟨hr A hd, patch_flux hd⟩

def HomogeneousLoad (hd : IsSmoothBoundedDomain Ω) (F : smoothTests) (w : FieldSpace Ω) :=
  w ∈ closure (range (gradMap hd)) ∧ ∀ q : smoothTests, ⟪w, gradMap hd q⟫_ℝ =
    ∫ y in Ω, Laplacian.laplacian F.val y * q.val y

lemma remove_boundary_load (hd : IsSmoothBoundedDomain Ω)
    {g : Euclidean3 → ℝ} (hg : ContDiff ℝ ∞ g) {w : FieldSpace Ω} (hw : WeakGradient hd g w) :
    ∃ b : ℝ, 0 < b ∧ ∃ F, HomogeneousLoad hd F (b • w - gradMap hd F) := by
  have hg' : SmoothBoundaryData Ω g :=
    fun y _ => ⟨univ, g, isOpen_univ, mem_univ y, hg.contDiffOn, fun _ _ => rfl⟩
  obtain ⟨f, hf, _, hn⟩ := smooth_lift hd hg'
  let F : smoothTests := ⟨f, hf⟩
  obtain ⟨b, hb, h⟩ := green_formula hd
  obtain ⟨N, _, hN, he⟩ := h F
  have heq : EqOn N g (frontier Ω) := data_unique hd hN hn
  refine ⟨b, hb, F, ?_, fun q => ?_⟩
  · let K := (LinearMap.range (gradMap hd)).topologicalClosure
    exact K.sub_mem (K.smul_mem b hw.1)
      (subset_closure (show gradMap hd F ∈ range (gradMap hd) from ⟨F, rfl⟩))
  · rw [inner_sub_left, real_inner_smul_left, hw.2, he,
      setIntegral_congr_fun isClosed_frontier.measurableSet
        (show EqOn (fun y => N y * q.val y) (fun y => g y * q.val y) (frontier Ω)
          from fun _ hy => congrArg (· * _) (heq hy)), sub_sub_cancel]

lemma homogeneous_potential (hd : IsSmoothBoundedDomain Ω) {F : smoothTests} {w : FieldSpace Ω}
    (hw : HomogeneousLoad hd F w) :
    ∃ u, Approximates hd u w ∧ DistributionalGradient Ω u w ∧
      ∀ q : smoothTests, tsupport q.val ⊆ Ω →
        (∫ y in Ω, u y * Laplacian.laplacian q.val y) =
          -(∫ y in Ω, Laplacian.laplacian F.val y * q.val y) := by
  obtain ⟨u, hu⟩ := reconstruct hd hw.1
  refine ⟨u, hu, potential_derivative hd hu, ?_⟩
  obtain ⟨p, hp, ht⟩ := hu
  intro q hq
  have hlim := scalar_pair_limit hd hp (lap_cont q)
  have hlim' := (ht.inner (tendsto_const_nhds (x := gradMap hd q)) (𝕜 := ℝ)).neg
  rw [hw.2] at hlim'
  exact tendsto_nhds_unique hlim (hlim'.congr' (Eventually.of_forall fun n =>
    (green_interior hd (p n) q hq).symm))

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x : Euclidean3}

abbrev SquareSpace (Ω : Set Euclidean3) := Lp ℝ 2 (volume.restrict Ω)

lemma square_mem (hd : IsSmoothBoundedDomain Ω) (p : smoothTests) :
    MemLp p.val 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hd.2.2.1.measure_lt_top⟩
  have hc := (test_smooth p).continuous
  obtain ⟨C, hC⟩ := (compact_closure hd).exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable C <|
    (ae_restrict_mem hd.1.measurableSet).mono fun y hy => hC y (subset_closure hy)

def squareMap (hd : IsSmoothBoundedDomain Ω) (p : smoothTests) : SquareSpace Ω :=
  (square_mem hd p).toLp _

def squared (p : smoothTests) : smoothTests :=
  ⟨fun y => p.val y * p.val y, (test_smooth p).mul (test_smooth p)⟩

lemma square_norm (hd : IsSmoothBoundedDomain Ω) (p : smoothTests) :
    ‖squareMap hd p‖ ^ 2 = ∫ y in Ω, (squared p).val y := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  unfold squareMap
  filter_upwards [(square_mem hd p).coeFn_toLp] with y hy
  rw [Real.inner_apply, hy]
  rfl

lemma sq_gradient (p : smoothTests) (y : Euclidean3) :
    gradient (squared p).val y = (2 * p.val y) • gradient p.val y := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_gradient_left, real_inner_smul_left, inner_gradient_left]
  change fderiv ℝ (fun z => p.val z * p.val z) y w = _
  have hp := (test_smooth p).differentiable (by simp) y
  rw [fderiv_fun_mul hp hp, add_apply, smul_apply, smul_eq_mul]
  ring

lemma sq_variation (hd : IsSmoothBoundedDomain Ω) (p : smoothTests) :
    variation Ω (squared p) ≤ 2 * (‖squareMap hd p‖ * ‖gradMap hd p‖) := by
  have h₁ := (square_mem hd p).norm
  have h₂ := (gradient_mem hd p).norm
  have he : variation Ω (squared p) = 2 * ⟪h₁.toLp _, h₂.toLp _⟫_ℝ := by
    rw [L2.inner_def, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp] with y hy hz
    rw [sq_gradient, norm_smul, norm_mul, Real.inner_apply, hy, hz, mul_assoc]
    norm_num
  have hnorm : ‖h₁.toLp _‖ * ‖h₂.toLp _‖ = ‖squareMap hd p‖ * ‖gradMap hd p‖ := by
    change _ = ‖(square_mem hd p).toLp _‖ * ‖(gradient_mem hd p).toLp _‖
    simp only [Lp.norm_toLp, eLpNorm_norm]
  rw [he, ← hnorm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact norm_inner_le_norm _ _)

lemma mean_variation (hd : IsSmoothBoundedDomain Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : smoothTests,
      (∫ y in Ω, ‖p.val y - meanTest Ω p‖) ≤ C * variation Ω p := by
  obtain ⟨a, ha⟩ := good_interior hd
  have hg : ∀ y ∈ closure Ω, GoodAt Ω a y := by
    intro y hy
    by_cases h : y ∈ Ω
    · exact ha y h
    · exact good_boundary hd ha (by rw [hd.1.frontier_eq]; exact ⟨hy, h⟩)
  obtain ⟨C, hC⟩ := control_global hd hg
  refine ⟨2 * |C|, by positivity, fun p => ?_⟩
  rw [mul_assoc]
  exact (mean_cost hd p (a p)).trans (mul_le_mul_of_nonneg_left ((hC p).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (integral_nonneg fun _ => norm_nonneg _)))
    (by norm_num))

lemma scalar_sq_bound (x a : ℝ) : x * x ≤ ‖x * x - a‖ + Real.sqrt a * ‖x‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |x| (Real.sqrt a) with h | h
  · have hs := mul_le_mul_of_nonneg_right h (abs_nonneg x)
    rw [← sq, sq_abs, sq] at hs
    exact hs.trans (le_add_of_nonneg_left (abs_nonneg _))
  · have hs := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg a)
    rw [← sq] at hs
    have ha : a ≤ Real.sqrt a ^ 2 := by
      rcases le_total 0 a with ha | ha
      · rw [Real.sq_sqrt ha]
      · exact ha.trans (sq_nonneg _)
    linarith [le_abs_self (x * x - a)]

lemma sq_deviation (hd : IsSmoothBoundedDomain Ω) (p : smoothTests) :
    ‖squareMap hd p‖ ^ 2 ≤ (∫ y in Ω, ‖(squared p).val y - meanTest Ω (squared p)‖) +
      (‖squareMap hd p‖ / Real.sqrt (volume.real Ω)) * (∫ y in Ω, ‖p.val y‖) := by
  have h : Real.sqrt (meanTest Ω (squared p)) =
      ‖squareMap hd p‖ / Real.sqrt (volume.real Ω) := by
    rw [meanTest, ← square_norm hd, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [← h, ← integral_const_mul, square_norm hd]
  have h₁ : IntegrableOn (fun y => ‖(squared p).val y - meanTest Ω (squared p)‖) Ω :=
    int_bounded ((test_smooth _).continuous.sub continuous_const).norm hd.2.2.1
  have h₂ : IntegrableOn (fun y => Real.sqrt (meanTest Ω (squared p)) * ‖p.val y‖) Ω :=
    int_bounded (continuous_const.mul (test_smooth p).continuous.norm) hd.2.2.1
  rw [← integral_add h₁ h₂]
  exact integral_mono (int_bounded (test_smooth _).continuous hd.2.2.1) (h₁.add h₂)
    fun y => scalar_sq_bound _ _

lemma square_control (hd : IsSmoothBoundedDomain Ω) :
    ∃ C : ℝ, ∀ p : smoothTests, ‖squareMap hd p‖ ≤ C * ‖gradMap hd p‖ +
      (∫ y in Ω, ‖p.val y‖) / Real.sqrt (volume.real Ω) := by
  obtain ⟨C, hc, hC⟩ := mean_variation hd
  refine ⟨2 * C, fun p => ?_⟩
  rcases (norm_nonneg (squareMap hd p)).eq_or_lt with hz | hz
  · rw [← hz]
    have h : 0 ≤ ∫ y in Ω, ‖p.val y‖ := integral_nonneg fun _ => norm_nonneg _
    positivity
  apply le_of_mul_le_mul_left _ hz
  have h := (hC (squared p)).trans (mul_le_mul_of_nonneg_left (sq_variation hd p) hc)
  have he := (sq_deviation hd p).trans (add_le_add h le_rfl)
  rw [← sq]
  exact he.trans (le_of_eq (by ring))

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x : Euclidean3}

lemma square_sub (hd : IsSmoothBoundedDomain Ω) (p q : smoothTests) :
    squareMap hd (p - q) = squareMap hd p - squareMap hd q := by
  apply Lp.ext
  unfold squareMap
  refine ((square_mem hd (p - q)).coeFn_toLp.trans ?_).trans (Lp.coeFn_sub _ _).symm
  filter_upwards [(square_mem hd p).coeFn_toLp, (square_mem hd q).coeFn_toLp] with y hy hz
  rw [Pi.sub_apply, hy, hz]
  rfl

lemma scalar_sub (hd : IsSmoothBoundedDomain Ω) (p q : smoothTests) :
    (∫ y in Ω, ‖(p - q : smoothTests).val y‖) = dist (scalarMap hd p) (scalarMap hd q) := by
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (scalarMap hd p) (scalarMap hd q), scalar_ae hd p,
    scalar_ae hd q] with y hy hp hq
  rw [hy, Pi.sub_apply, hp, hq]
  rfl

lemma square_cauchy (hd : IsSmoothBoundedDomain Ω) (p : ℕ → smoothTests)
    (hp : CauchySeq (fun i => scalarMap hd (p i))) (hg : CauchySeq (fun i => gradMap hd (p i))) :
    CauchySeq (fun i => squareMap hd (p i)) := by
  obtain ⟨C, hC⟩ := square_control hd
  rw [cauchySeq_iff_tendsto_dist_atTop_0] at hp hg ⊢
  have h := (hg.const_mul C).add (hp.div_const (Real.sqrt (volume.real Ω)))
  rw [mul_zero, zero_div, add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => dist_nonneg) (fun n => ?_)
  have he := hC (p n.1 - p n.2)
  rw [square_sub, map_sub, scalar_sub, ← dist_eq_norm, ← dist_eq_norm] at he
  exact he

def HOneApprox (hd : IsSmoothBoundedDomain Ω) (u : SquareSpace Ω) (w : FieldSpace Ω) :=
  ∃ p : ℕ → smoothTests, Tendsto (fun n => squareMap hd (p n)) atTop (𝓝 u) ∧
    Tendsto (fun n => gradMap hd (p n)) atTop (𝓝 w)

lemma upgrade_potential (hd : IsSmoothBoundedDomain Ω) {u : ScalarSpace Ω}
    {w : FieldSpace Ω} (ha : Approximates hd u w) :
    ∃ z : SquareSpace Ω, z =ᵐ[volume.restrict Ω] u ∧ HOneApprox hd z w := by
  obtain ⟨p, hp, hg⟩ := ha
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (square_cauchy hd p hp.cauchySeq hg.cauchySeq)
  refine ⟨z, ?_, p, hz, hg⟩
  apply tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp hz)
  apply (tendstoInMeasure_of_tendsto_Lp hp).congr_left
  exact fun i => (scalar_ae hd (p i)).trans (square_mem hd (p i)).coeFn_toLp.symm

theorem h_one_potential (hd : IsSmoothBoundedDomain Ω) {w : FieldSpace Ω}
    {g : Euclidean3 → ℝ} (hw : WeakGradient hd g w) :
    ∃ (u : ScalarSpace Ω) (z : SquareSpace Ω), z =ᵐ[volume.restrict Ω] u ∧
      HOneApprox hd z w ∧ DistributionalGradient Ω u w ∧ DistributionallyHarmonic Ω u := by
  obtain ⟨u, hu, hg, hh⟩ := weak_potential hd hw
  obtain ⟨z, he, hz⟩ := upgrade_potential hd hu
  exact ⟨u, z, he, hz, hg, hh⟩

def HomogeneousRegularity (hd : IsSmoothBoundedDomain Ω) :=
  ∀ (F : smoothTests) (w : FieldSpace Ω), HomogeneousLoad hd F w →
    ∀ (u : ScalarSpace Ω) (z : SquareSpace Ω), z =ᵐ[volume.restrict Ω] u →
      HOneApprox hd z w → DistributionalGradient Ω u w →
      (∀ q : smoothTests, tsupport q.val ⊆ Ω →
        (∫ y in Ω, u y * Laplacian.laplacian q.val y) =
          -(∫ y in Ω, Laplacian.laplacian F.val y * q.val y)) →
      ∃ f, SmoothToBoundary Ω f ∧ gradient f =ᵐ[volume.restrict Ω] w

lemma homogeneous_realize (hd : IsSmoothBoundedDomain Ω) (hr : HomogeneousRegularity hd)
    (F : smoothTests) (w : FieldSpace Ω) (hw : HomogeneousLoad hd F w) :
    ∃ p : smoothTests, gradMap hd p = w := by
  obtain ⟨u, hu, hg, hl⟩ := homogeneous_potential hd hw
  obtain ⟨z, he, hz⟩ := upgrade_potential hd hu
  obtain ⟨f, hf, hfg⟩ := hr F w hw u z he hz hg hl
  obtain ⟨P, hP, hpf⟩ := extend_closure hd seeley hf
  let p : smoothTests := ⟨P, hP⟩
  refine ⟨p, Lp.ext ((gradient_mem hd p).coeFn_toLp.trans (EventuallyEq.trans ?_ hfg))⟩
  filter_upwards [ae_restrict_mem hd.1.measurableSet] with y hy
  have h : f =ᶠ[𝓝 y] P := hpf.eventuallyEq_of_mem (mem_of_superset (hd.1.mem_nhds hy) subset_closure)
  change gradient P y = gradient f y
  rw [gradient, gradient, h.fderiv_eq]

lemma regular_of_homogeneous (hd : IsSmoothBoundedDomain Ω) (hr : HomogeneousRegularity hd) :
    WeakRegularity hd := by
  intro g hg w hw
  obtain ⟨b, hb, F, hF⟩ := remove_boundary_load hd hg hw
  obtain ⟨p, hp⟩ := homogeneous_realize hd hr _ _ hF
  let q := b⁻¹ • (p + F)
  have hq : gradMap hd q = w := by
    rw [show q = b⁻¹ • (p + F) from rfl, map_smul, map_add, hp, sub_add_cancel,
      inv_smul_smul₀ hb.ne']
  refine ⟨q.val, ⟨(test_smooth q).contDiffOn, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨W, r, hr'⟩ := hd.2.2.2 y hy
    obtain ⟨c⟩ := flatten hr'
    exact ⟨c, (test_smooth q).comp_contDiffOn (c.inverse.mono inter_subset_left)⟩
  · rw [← hq]
    exact (gradient_mem hd q).coeFn_toLp.symm

theorem reduction_homogeneous
    (hr : ∀ Ω : Set Euclidean3, ∀ hd : IsSmoothBoundedDomain Ω, HomogeneousRegularity hd) :
    type_of% @OMA.S_mo_412149.main :=
  reduction_regular fun A hd => regular_of_homogeneous hd (hr A hd)

lemma homogeneous_unique (hd : IsSmoothBoundedDomain Ω) {F : smoothTests}
    {w v : FieldSpace Ω} (hw : HomogeneousLoad hd F w) (hv : HomogeneousLoad hd F v) :
    w = v := by
  let K := (LinearMap.range (gradMap hd)).topologicalClosure
  have hk : w - v ∈ closure (range (gradMap hd)) := K.sub_mem hw.1 hv.1
  have he : closure (range (gradMap hd)) ⊆ {z | ⟪w - v, z⟫_ℝ = 0} := by
    apply closure_minimal _ (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
    rintro _ ⟨q, rfl⟩
    change ⟪w - v, gradMap hd q⟫_ℝ = 0
    rw [inner_sub_left, hw.2, hv.2, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (show ⟪w - v, w - v⟫_ℝ = 0 from he hk))

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x v : Euclidean3}

structure FlatRegion where
  D : Euclidean3 →L[ℝ] ℝ
  b : ℝ
  r : ℝ
  pos : 0 < r
  shape : (D = 0 ∧ b = 1) ∨ (Function.Surjective D ∧ b = 0)

def FlatRegion.side (P : FlatRegion) := P.D ⁻¹' Iio P.b

def FlatRegion.cap (P : FlatRegion) := ball (0 : Euclidean3) P.r ∩ P.side

lemma FlatRegion.openCap (P : FlatRegion) : IsOpen P.cap :=
  isOpen_ball.inter (isOpen_Iio.preimage P.D.continuous)

lemma FlatRegion.bounded (P : FlatRegion) : Bornology.IsBounded P.cap :=
  isBounded_ball.subset inter_subset_left

structure ShearPatch (Ω : Set Euclidean3) (x : Euclidean3) where
  P : FlatRegion
  e : Euclidean3 ≃ₜ Euclidean3
  center : e 0 = x
  smooth : ContDiff ℝ ∞ e
  inverse : ContDiff ℝ ∞ e.symm
  vol : MeasurePreserving e volume volume
  localSide : ∀ y ∈ ball 0 P.r, e y ∈ Ω ↔ y ∈ P.side

def planeShift (z : BasePlane) (f : BasePlane → ℝ) (hf : ContDiff ℝ ∞ f) :
    BasePlane × ℝ ≃ₜ BasePlane × ℝ where
  toFun p := (z + p.1, p.2 + f (z + p.1))
  invFun p := (p.1 - z, p.2 - f p.1)
  left_inv := by intro p; simp
  right_inv := by intro p; simp
  continuous_toFun := by have := hf.continuous; fun_prop
  continuous_invFun := by have := hf.continuous; fun_prop

lemma planeShift_vol (z : BasePlane) {f : BasePlane → ℝ} (hf : ContDiff ℝ ∞ f) :
    MeasurePreserving (planeShift z f hf) volume volume := by
  refine (measurePreserving_add_left (volume : Measure BasePlane) z).skew_product
    (g := fun y t => t + f (z + y)) ?_ ?_
  · exact (continuous_snd.add (hf.continuous.comp (continuous_const.add continuous_fst))).measurable
  · exact Eventually.of_forall fun y => (measurePreserving_add_right volume (f (z + y))).map_eq

lemma graph_shear (hd : IsSmoothBoundedDomain Ω) (hx : x ∈ frontier Ω)
    (A : AxialFrame v) {f : BasePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (ho : IsOpen U) (hu : x ∈ U) (hb : Below A f Ω U) :
    Nonempty (ShearPatch Ω x) := by
  let z := (A.X x).1
  have hfx : f z = (A.X x).2 := by
    obtain ⟨a, ha⟩ := (graph_frontier hd A hf ho hb hu).mp hx
    unfold z
    rw [← ha, graph_coords]
  let e := (A.X.toHomeomorph.trans (planeShift z f hf)).trans A.X.symm.toHomeomorph
  have hc : e 0 = x := by
    change A.X.symm (z + (A.X 0).1, (A.X 0).2 + f (z + (A.X 0).1)) = x
    simp only [map_zero, Prod.fst_zero, Prod.snd_zero, add_zero, zero_add, hfx]
    exact A.X.symm_apply_apply x
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp
    (e.continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds (hc.symm ▸ hu : e 0 ∈ U)))
  let D := (ContinuousLinearMap.snd ℝ BasePlane ℝ).comp A.X.toContinuousLinearMap
  have hD : Function.Surjective D := by
    intro t
    refine ⟨A.X.symm (0, t), ?_⟩
    change (A.X (A.X.symm (0, t))).2 = t
    rw [A.X.apply_symm_apply]
  refine ⟨⟨⟨D, 0, r, hr, Or.inr ⟨hD, rfl⟩⟩, e, hc, ?_, ?_, ?_, ?_⟩⟩
  · have h := contDiff_const (n := ∞) (c := z) |>.add A.X.contDiff.fst
    exact A.X.symm.contDiff.comp (h.prodMk (A.X.contDiff.snd.add (hf.comp h)))
  · exact A.X.symm.contDiff.comp ((A.X.contDiff.fst.sub (contDiff_const (c := z))).prodMk
      (A.X.contDiff.snd.sub (hf.comp A.X.contDiff.fst)))
  · have hm : MeasurePreserving A.X volume volume :=
      A.volume_map.symm A.X.symm.toHomeomorph.toMeasurableEquiv
    exact A.volume_map.comp ((planeShift_vol z hf).comp hm)
  · intro y hy
    rw [hb _ (hs hy)]
    change (A.X (A.X.symm (z + (A.X y).1, (A.X y).2 + f (z + (A.X y).1)))).2 <
      f (A.X (A.X.symm (z + (A.X y).1, (A.X y).2 + f (z + (A.X y).1)))).1 ↔
      (A.X y).2 < 0
    rw [A.X.apply_symm_apply]
    change (A.X y).2 + f (z + (A.X y).1) < f (z + (A.X y).1) ↔ (A.X y).2 < 0
    constructor <;> intro h <;> linarith

theorem shear_patch (hd : IsSmoothBoundedDomain Ω) (hx : x ∈ closure Ω) :
    Nonempty (ShearPatch Ω x) := by
  by_cases hi : x ∈ Ω
  · obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp hd.1 x hi
    refine ⟨⟨⟨0, 1, r, hr, Or.inl ⟨rfl, rfl⟩⟩, Homeomorph.addLeft x, add_zero x,
      contDiff_const.add contDiff_id, ?_, measurePreserving_add_left volume x, ?_⟩⟩
    · exact contDiff_const.add contDiff_id
    · intro y hy
      change x + y ∈ Ω ↔ (0 : ℝ) < 1
      refine iff_of_true (hs ?_) zero_lt_one
      simpa [mem_ball, dist_eq_norm] using hy
  have hx' : x ∈ frontier Ω := by rw [hd.1.frontier_eq]; exact ⟨hx, hi⟩
  obtain ⟨W, g, hg⟩ := hd.2.2.2 x hx'
  let a := NormedSpace.normalize (gradient g x)
  have ha := NormedSpace.norm_normalize hg.2.2.2.2.1
  have hp : 0 < fderiv ℝ g x a := by
    rw [derivative_normal, real_inner_self_eq_norm_sq, ha, one_pow, mul_one]
    exact norm_pos_iff.mpr hg.2.2.2.2.1
  obtain ⟨A⟩ := frame_exists ha
  obtain ⟨T, f, ht, hxt, _, hf, hb⟩ := subgraph_patch hg hp A
  exact graph_shear hd hx' A hf ht hxt hb

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x v : Euclidean3}

abbrev EndThree := Euclidean3 →L[ℝ] Euclidean3

def transposeThree : EndThree →L[ℝ] EndThree where
  toFun := ContinuousLinearMap.adjoint
  map_add' := map_add _
  map_smul' := by intro c f; simp
  cont := ContinuousLinearMap.adjoint.continuous

lemma gradient_compose {f : Euclidean3 → ℝ} {e : Euclidean3 → Euclidean3}
    (hf : ContDiff ℝ ∞ f) (he : ContDiff ℝ ∞ e) (y : Euclidean3) :
    gradient (f ∘ e) y = transposeThree (fderiv ℝ e y) (gradient f (e y)) := by
  apply ext_inner_right ℝ
  intro t
  rw [inner_gradient_left, fderiv_comp _ (hf.differentiable (by simp) _)
    (he.differentiable (by simp) _), ContinuousLinearMap.comp_apply, ← inner_gradient_left]
  exact (ContinuousLinearMap.adjoint_inner_left _ _ _).symm

variable (c : ShearPatch Ω x)

def ShearPatch.J (y : Euclidean3) := fderiv ℝ c.e y

def ShearPatch.K (y : Euclidean3) := fderiv ℝ c.e.symm (c.e y)

def ShearPatch.metric (y : Euclidean3) := (c.K y).comp (transposeThree (c.K y))

lemma ShearPatch.jSmooth : ContDiff ℝ ∞ c.J := c.smooth.fderiv_right (by simp)

lemma ShearPatch.kSmooth : ContDiff ℝ ∞ c.K :=
  (c.inverse.fderiv_right (m := ∞) (by simp)).comp c.smooth

lemma ShearPatch.metricSmooth : ContDiff ℝ ∞ c.metric :=
  c.kSmooth.clm_comp (transposeThree.contDiff.comp c.kSmooth)

lemma ShearPatch.kj (y v : Euclidean3) : c.K y (c.J y v) = v := by
  have h := fderiv_comp y (c.inverse.differentiable (by simp) (c.e y))
    (c.smooth.differentiable (by simp) y)
  rw [show c.e.symm ∘ c.e = id from funext c.e.symm_apply_apply, fderiv_id] at h
  exact DFunLike.congr_fun h.symm v

lemma ShearPatch.jk (y v : Euclidean3) : c.J y (c.K y v) = v := by
  have h := fderiv_comp (c.e y) (c.smooth.differentiable (by simp) (c.e.symm (c.e y)))
    (c.inverse.differentiable (by simp) (c.e y))
  rw [show c.e ∘ c.e.symm = id from funext c.e.apply_symm_apply, fderiv_id,
    c.e.symm_apply_apply] at h
  exact DFunLike.congr_fun h.symm v

lemma ShearPatch.cancel (y v : Euclidean3) :
    transposeThree (c.J y) (transposeThree (c.K y) v) = v := by
  apply ext_inner_right ℝ
  intro t
  change ⟪(c.J y).adjoint ((c.K y).adjoint v), t⟫_ℝ = _
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, c.kj]

lemma ShearPatch.cancel' (y v : Euclidean3) :
    transposeThree (c.K y) (transposeThree (c.J y) v) = v := by
  apply ext_inner_right ℝ
  intro t
  change ⟪(c.K y).adjoint ((c.J y).adjoint v), t⟫_ℝ = _
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, c.jk]

lemma ShearPatch.pair (y v w : Euclidean3) :
    ⟪c.metric y v, w⟫_ℝ = ⟪transposeThree (c.K y) v, transposeThree (c.K y) w⟫_ℝ :=
  (ContinuousLinearMap.adjoint_inner_right (c.K y) (transposeThree (c.K y) v) w).symm

lemma ShearPatch.symmetric (y v w : Euclidean3) :
    ⟪c.metric y v, w⟫_ℝ = ⟪v, c.metric y w⟫_ℝ := by
  rw [real_inner_comm (c.metric y w) v, c.pair, c.pair, real_inner_comm]

def EllipticOn (A : Euclidean3 → EndThree) (S : Set Euclidean3) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ y ∈ S, ∀ t : Euclidean3, a * ‖t‖ ^ 2 ≤ ⟪A y t, t⟫_ℝ

lemma ShearPatch.elliptic : EllipticOn c.metric (ball 0 c.P.r) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euclidean3) c.P.r).exists_bound_of_continuousOn
    (transposeThree.contDiff.comp c.jSmooth).continuous.continuousOn
  have hp : 0 < (max 1 M) ^ 2 := by positivity
  refine ⟨_, inv_pos.mpr hp, fun y hy t => ?_⟩
  rw [c.pair, real_inner_self_eq_norm_sq, inv_mul_le_iff₀ hp, ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have h := (transposeThree (c.J y)).le_opNorm (transposeThree (c.K y) t)
  rw [c.cancel] at h
  exact h.trans (mul_le_mul_of_nonneg_right ((hM y (ball_subset_closedBall hy)).trans
    (le_max_right _ _)) (norm_nonneg _))

open Laplacian InnerProductSpace

lemma smooth_lap (p : smoothTests) : ContDiff ℝ ∞ (Laplacian.laplacian p.val) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply ContDiff.sum
  intro i _
  let v := stdOrthonormalBasis ℝ Euclidean3 i
  have he := funext (second_eq p v)
  rw [← he]
  exact test_smooth _

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x v : Euclidean3}

variable {E : Type} [NormedAddCommGroup E]

def LTwoLimit (U : Set Euclidean3) (f : ℕ → Euclidean3 → E) (g : Euclidean3 → E) : Prop :=
  Tendsto (fun n => eLpNorm (f n - g) 2 (volume.restrict U)) atTop (𝓝 0)

lemma ltLimit_of_lp {p : ℕ → Lp E 2 (volume.restrict U)} {z : Lp E 2 (volume.restrict U)}
    {f : ℕ → Euclidean3 → E} (hp : Tendsto p atTop (𝓝 z))
    (he : ∀ n, ⇑(p n) =ᵐ[volume.restrict U] f n) : LTwoLimit U f z := by
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' p z).mp hp).congr' (Eventually.of_forall fun n => ?_)
  exact eLpNorm_congr_ae ((he n).sub EventuallyEq.rfl)

lemma LTwoLimit.move {f : ℕ → Euclidean3 → E} {g : Euclidean3 → E}
    (h : LTwoLimit U f g) {e : Euclidean3 → Euclidean3}
    (hm : MeasurePreserving e volume volume) (hu : MeasurableSet U) (hs : MapsTo e V U)
    (hf : ∀ n, Continuous (f n)) (hg : MemLp g 2 (volume.restrict U)) :
    LTwoLimit V (fun n => f n ∘ e) (g ∘ e) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun n => ?_)
  have he := eLpNorm_comp_measurePreserving (p := 2)
    ((hf n).aestronglyMeasurable.sub hg.1) (hm.restrict_preimage hu)
  exact (eLpNorm_mono_measure ((f n - g) ∘ e)
    (Measure.restrict_mono (show V ⊆ e ⁻¹' U from hs) le_rfl)).trans he.le

lemma LTwoLimit.apply_matrix {f : ℕ → Euclidean3 → Euclidean3} {g : Euclidean3 → Euclidean3}
    (h : LTwoLimit U f g) (hu : IsOpen U) (hb : Bornology.IsBounded U)
    {A : Euclidean3 → EndThree} (ha : Continuous A) :
    LTwoLimit U (fun n y => A y (f n y)) (fun y => A y (g y)) := by
  obtain ⟨C, hc⟩ := hb.isCompact_closure.exists_bound_of_continuousOn ha.continuousOn
  have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) h (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun n => eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ _)
  filter_upwards [ae_restrict_mem hu.measurableSet] with y hy
  simp only [Pi.sub_apply, ← map_sub]
  exact (A y).le_of_opNorm_le (hc y (subset_closure hy)) _

lemma mem_matrix {g : Euclidean3 → Euclidean3} (hg : MemLp g 2 (volume.restrict U))
    (hu : IsOpen U) (hb : Bornology.IsBounded U)
    {A : Euclidean3 → EndThree} (ha : Continuous A) :
    MemLp (fun y => A y (g y)) 2 (volume.restrict U) := by
  obtain ⟨C, hc⟩ := hb.isCompact_closure.exists_bound_of_continuousOn ha.continuousOn
  refine hg.of_le_mul (c := C) ?_ ?_
  · exact (ContinuousLinearMap.id ℝ EndThree).aestronglyMeasurable_comp₂
      ha.aestronglyMeasurable hg.1
  · filter_upwards [ae_restrict_mem hu.measurableSet] with y hy
    exact (A y).le_of_opNorm_le (hc y (subset_closure hy)) _

def FlatApprox (U : Set Euclidean3) (z : Euclidean3 → ℝ) (w : Euclidean3 → Euclidean3) : Prop :=
  MemLp z 2 (volume.restrict U) ∧ MemLp w 2 (volume.restrict U) ∧
    ∃ p : ℕ → smoothTests, LTwoLimit U (fun n => (p n).val) z ∧
      LTwoLimit U (fun n => gradient (p n).val) w

variable (c : ShearPatch Ω x)

def ShearPatch.field (w : Euclidean3 → Euclidean3) (y : Euclidean3) :=
  transposeThree (c.J y) (w (c.e y))

lemma ShearPatch.maps : MapsTo c.e c.P.cap Ω :=
  fun _ hy => (c.localSide _ hy.1).mpr hy.2

lemma ShearPatch.mem {f : Euclidean3 → E} (ho : IsOpen Ω)
    (hf : MemLp f 2 (volume.restrict Ω)) :
    MemLp (f ∘ c.e) 2 (volume.restrict c.P.cap) :=
  (hf.comp_measurePreserving (c.vol.restrict_preimage ho.measurableSet)).mono_measure
    (Measure.restrict_mono (show c.P.cap ⊆ c.e ⁻¹' Ω from c.maps) le_rfl)

lemma ShearPatch.approx (hd : IsSmoothBoundedDomain Ω) {z : SquareSpace Ω}
    {w : FieldSpace Ω} (hp : HOneApprox hd z w) :
    FlatApprox c.P.cap (z ∘ c.e) (c.field w) := by
  obtain ⟨p, hp, hw⟩ := hp
  have hA := (transposeThree.contDiff.comp c.jSmooth).continuous
  have hz := ltLimit_of_lp hp (fun n => (square_mem hd (p n)).coeFn_toLp)
  have hg := ltLimit_of_lp hw (fun n => (gradient_mem hd (p n)).coeFn_toLp)
  let q : ℕ → smoothTests := fun n => ⟨(p n).val ∘ c.e, (test_smooth _).comp c.smooth⟩
  refine ⟨c.mem hd.1 (Lp.memLp z), mem_matrix (c.mem hd.1 (Lp.memLp w)) c.P.openCap
    c.P.bounded hA, q, hz.move c.vol hd.1.measurableSet c.maps
    (fun n => (test_smooth (p n)).continuous) (Lp.memLp z), ?_⟩
  have he : (fun n => gradient (q n).val) =
      fun n y => transposeThree (c.J y) (gradient (p n).val (c.e y)) :=
    funext fun n => funext fun y => gradient_compose (test_smooth (p n)) c.smooth y
  rw [he]
  exact (hg.move c.vol hd.1.measurableSet c.maps (fun n => grad_cont (p n))
    (Lp.memLp w)).apply_matrix c.P.openCap c.P.bounded hA

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x v : Euclidean3}

def LocalEquation (P : FlatRegion) (A : Euclidean3 → EndThree) (f : Euclidean3 → ℝ)
    (w : Euclidean3 → Euclidean3) : Prop :=
  ∀ q : smoothTests, tsupport q.val ⊆ ball 0 P.r →
    (∫ y in P.cap, ⟪A y (w y), gradient q.val y⟫_ℝ) =
      ∫ y in P.cap, f y * q.val y

lemma gradient_zero_off (q : smoothTests) (hy : x ∉ tsupport q.val) :
    gradient q.val x = 0 := by
  have he : q.val =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hy
  rw [gradient, he.fderiv_eq, fderiv_const_apply, map_zero]

variable (c : ShearPatch Ω x)

lemma ShearPatch.localIntegral (hd : IsSmoothBoundedDomain Ω)
    {f g : Euclidean3 → ℝ} (he : ∀ y, f (c.e y) = g y)
    (hz : ∀ y ∉ ball 0 c.P.r, g y = 0) :
    (∫ y in Ω, f y) = ∫ y in c.P.cap, g y := by
  rw [← c.vol.setIntegral_preimage_emb c.e.measurableEmbedding f Ω,
    ← integral_indicator (hd.1.measurableSet.preimage c.e.measurable),
    ← integral_indicator c.P.openCap.measurableSet]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  by_cases hy : y ∈ ball 0 c.P.r
  · have hi : y ∈ c.e ⁻¹' Ω ↔ y ∈ c.P.cap := by
      rw [mem_preimage, c.localSide y hy, FlatRegion.cap, mem_inter_iff, and_iff_right hy]
    by_cases h : y ∈ c.P.cap
    · rw [indicator_of_mem (hi.mpr h), indicator_of_mem h, he]
    · rw [indicator_of_notMem (mt hi.mp h), indicator_of_notMem h]
  · simp [indicator, he, hz y hy]

lemma ShearPatch.equation (hd : IsSmoothBoundedDomain Ω) {F : smoothTests}
    {w : FieldSpace Ω} (hw : HomogeneousLoad hd F w) :
    LocalEquation c.P c.metric (Laplacian.laplacian F.val ∘ c.e) (c.field w) := by
  intro q hq
  let t : smoothTests := ⟨q.val ∘ c.e.symm, (test_smooth q).comp c.inverse⟩
  have ht (y) : t.val (c.e y) = q.val y := by simp [t]
  have hg (y) : gradient t.val (c.e y) = transposeThree (c.K y) (gradient q.val y) := by
    change gradient (q.val ∘ c.e.symm) (c.e y) = _
    rw [gradient_compose (test_smooth q) c.inverse, c.e.symm_apply_apply]
    rfl
  have he : (∫ y in Ω, ⟪w y, gradient t.val y⟫_ℝ) =
      ∫ y in Ω, Laplacian.laplacian F.val y * t.val y := by
    rw [← hw.2 t, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(gradient_mem hd t).coeFn_toLp] with y hy
    exact congrArg (inner ℝ (w y)) hy.symm
  refine Eq.trans (Eq.symm (c.localIntegral hd (f := fun y => ⟪w y, gradient t.val y⟫_ℝ)
    ?_ ?_)) (he.trans (c.localIntegral hd ?_ ?_))
  · intro y
    rw [hg, c.pair, ShearPatch.field, c.cancel']
  · intro y hy
    rw [gradient_zero_off q (mt (@hq y) hy), inner_zero_right]
  · intro y
    rw [ht]
    rfl
  · intro y hy
    rw [image_eq_zero_of_notMem_tsupport (mt (@hq y) hy), mul_zero]

def FlatProblem (P : FlatRegion) (A : Euclidean3 → EndThree)
    (f z : Euclidean3 → ℝ) (w : Euclidean3 → Euclidean3) : Prop :=
  ContDiff ℝ ∞ A ∧ (∀ y v t, ⟪A y v, t⟫_ℝ = ⟪v, A y t⟫_ℝ) ∧
    EllipticOn A (ball 0 P.r) ∧ ContDiff ℝ ∞ f ∧ FlatApprox P.cap z w ∧ LocalEquation P A f w

theorem ShearPatch.problem (hd : IsSmoothBoundedDomain Ω) {F : smoothTests}
    {w : FieldSpace Ω} {z : SquareSpace Ω}
    (hw : HomogeneousLoad hd F w) (ha : HOneApprox hd z w) :
    FlatProblem c.P c.metric (Laplacian.laplacian F.val ∘ c.e) (z ∘ c.e) (c.field w) :=
  ⟨c.metricSmooth, c.symmetric, c.elliptic, (smooth_lap F).comp c.smooth, c.approx hd ha,
    c.equation hd hw⟩

def LocalSmooth (U : Set Euclidean3) (x : Euclidean3) (z : Euclidean3 → ℝ) : Prop :=
  ∃ W F, IsOpen W ∧ x ∈ W ∧ ContDiffOn ℝ ∞ F W ∧ z =ᵐ[volume.restrict (U ∩ W)] F

def FlatRegularity : Prop :=
  ∀ P A f z w, FlatProblem P A f z w → LocalSmooth P.cap 0 z

lemma ShearPatch.liftLocal {z : Euclidean3 → ℝ} (h : LocalSmooth c.P.cap 0 (z ∘ c.e)) :
    LocalSmooth Ω x z := by
  obtain ⟨W, F, ho, hx, hf, he⟩ := h
  let B := ball (0 : Euclidean3) c.P.r ∩ W
  have hi : Ω ∩ (c.e.symm ⁻¹' B) = c.e '' (c.P.cap ∩ W) := by
    ext y
    obtain ⟨t, rfl⟩ := c.e.surjective y
    rw [mem_inter_iff, mem_preimage, c.e.symm_apply_apply, c.e.injective.mem_set_image]
    change c.e t ∈ Ω ∧ t ∈ ball 0 c.P.r ∩ W ↔ t ∈ (ball 0 c.P.r ∩ c.P.side) ∩ W
    simp only [mem_inter_iff]
    exact ⟨fun h => ⟨⟨h.2.1, (c.localSide _ h.2.1).mp h.1⟩, h.2.2⟩,
      fun h => ⟨(c.localSide _ h.1.1).mpr h.1.2, h.1.1, h.2⟩⟩
  refine ⟨c.e.symm ⁻¹' B, F ∘ c.e.symm, (isOpen_ball.inter ho).preimage c.e.symm.continuous,
    ?_, hf.comp c.inverse.contDiffOn (fun _ h => h.2), ?_⟩
  · rw [mem_preimage, show c.e.symm x = 0 from
      (congrArg c.e.symm c.center.symm).trans (c.e.symm_apply_apply 0)]
    exact ⟨mem_ball_self c.P.pos, hx⟩
  rw [hi, ← (c.vol.restrict_image_emb c.e.measurableEmbedding (c.P.cap ∩ W)).map_eq]
  apply c.e.measurableEmbedding.ae_map_iff.mpr
  filter_upwards [he] with y hy
  simpa using hy

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x v : Euclidean3}

lemma patch_ae (hd : IsSmoothBoundedDomain Ω) {z : Euclidean3 → ℝ}
    (hl : ∀ y ∈ closure Ω, LocalSmooth Ω y z) :
    ∃ p : smoothTests, z =ᵐ[volume.restrict Ω] p.val := by
  classical
  choose W F ho hw hf he using fun i : closure Ω => hl i.val i.property
  obtain ⟨s, p, hp, hs, _, hone⟩ := finite_partition (compact_closure hd) W ho hw
  refine ⟨⟨fun y => ∑ i : s, p i y * F i.val y,
    ContDiff.sum fun i _ => smooth_piece (hp i) (hs i) (ho i.val) (hf i.val)⟩, ?_⟩
  have ht : ∀ᵐ y ∂volume, ∀ i : s, y ∈ Ω ∩ W i.val → z y = F i.val y :=
    ae_all_iff.mpr fun i => ae_imp_of_ae_restrict (he i.val)
  filter_upwards [ae_restrict_mem hd.1.measurableSet, ae_restrict_of_ae ht] with y hy h
  calc
    z y = (∑ i, p i y) * z y := by rw [hone y (subset_closure hy), one_mul]
    _ = _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hit : y ∈ tsupport (p i)
      · rw [h i ⟨hy, hs i hit⟩]
      · rw [image_eq_zero_of_notMem_tsupport hit, zero_mul, zero_mul]

lemma distributional_pair (hd : IsSmoothBoundedDomain Ω) {u : ScalarSpace Ω}
    {w : FieldSpace Ω} (h : DistributionalGradient Ω u w)
    {p : smoothTests} (he : u =ᵐ[volume.restrict Ω] p.val)
    (q : smoothTests) (hs : tsupport q.val ⊆ Ω) (v : Euclidean3) :
    (∫ y in Ω, ⟪gradient p.val y, v⟫_ℝ * q.val y) = ∫ y in Ω, ⟪w y, v⟫_ℝ * q.val y := by
  apply neg_injective
  rw [← h q hs v]
  simp_rw [inner_gradient_left]
  refine (test_ibp hd p q hs v).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy]
  rfl

lemma identify_gradient (hd : IsSmoothBoundedDomain Ω) {u : ScalarSpace Ω}
    {w : FieldSpace Ω} (h : DistributionalGradient Ω u w)
    {p : smoothTests} (he : u =ᵐ[volume.restrict Ω] p.val) :
    gradient p.val =ᵐ[volume.restrict Ω] w := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hd.2.2.1.measure_lt_top⟩
  have H (v : Euclidean3) : ∀ᵐ y ∂volume.restrict Ω,
      ⟪gradient p.val y, v⟫_ℝ = ⟪w y, v⟫_ℝ := by
    let g := fun y => ⟪gradient p.val y, v⟫_ℝ
    let k := fun y => ⟪w y, v⟫_ℝ
    have hg : MemLp g 2 (volume.restrict Ω) := (gradient_mem hd p).inner_const v
    have hk : MemLp k 2 (volume.restrict Ω) := (Lp.memLp w).inner_const v
    have hi : IntegrableOn (g - k) Ω := (hg.sub hk).integrable (by norm_num)
    suffices hzero : ∀ᵐ y ∂volume, y ∈ Ω → (g - k) y = 0 by
      filter_upwards [(ae_restrict_iff' hd.1.measurableSet).mpr hzero] with y hy
      exact sub_eq_zero.mp hy
    apply hd.1.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn
    intro q hq _ hs
    let t : smoothTests := ⟨q, hq⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)]
    · have ht : MemLp q 2 (volume.restrict Ω) := square_mem hd t
      simp only [Pi.sub_apply, smul_eq_mul, sub_mul, mul_comm (q _)]
      exact (integral_sub (hg.integrable_mul ht) (hk.integrable_mul ht)).trans
        (sub_eq_zero.mpr (distributional_pair hd h he t hs v))
    · intro y hy
      rw [image_eq_zero_of_notMem_tsupport (mt (@hs y) hy), zero_smul]
  filter_upwards [ae_all_iff.mpr (fun i => H (EuclideanSpace.basisFun (Fin 3) ℝ i))] with y hy
  ext i
  simpa only [EuclideanSpace.inner_basisFun_real] using hy i

theorem homogeneous_of_flat (hd : IsSmoothBoundedDomain Ω) (hr : FlatRegularity) :
    HomogeneousRegularity hd := by
  intro F w hw u z he ha h _
  have hl (y) (hy : y ∈ closure Ω) : LocalSmooth Ω y z := by
    obtain ⟨c⟩ := shear_patch hd hy
    exact c.liftLocal (hr _ _ _ _ _ (c.problem hd hw ha))
  obtain ⟨p, hp⟩ := patch_ae hd hl
  refine ⟨p.val, ⟨(test_smooth p).contDiffOn, ?_⟩, identify_gradient hd h (he.symm.trans hp)⟩
  intro y hy
  obtain ⟨W, r, hr'⟩ := hd.2.2.2 y hy
  obtain ⟨c⟩ := flatten hr'
  exact ⟨c, (test_smooth p).comp_contDiffOn (c.inverse.mono inter_subset_left)⟩

theorem reduction_flat (hr : FlatRegularity) : type_of% @OMA.S_mo_412149.main :=
  reduction_homogeneous fun _ hd => homogeneous_of_flat hd hr

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x v : Euclidean3}

variable {P : FlatRegion} {r : ℝ}

def FlatRegion.shrink (P : FlatRegion) (hr : 0 < r) : FlatRegion :=
  ⟨P.D, P.b, r, hr, P.shape⟩

lemma FlatRegion.translate (hr : 0 < r) (hv : P.D v = 0) (hs : r + ‖v‖ ≤ P.r) :
    MapsTo (fun y => y + v) (P.shrink hr).cap P.cap := by
  rintro y ⟨hy, hy'⟩
  change y ∈ ball (0 : Euclidean3) r at hy
  change P.D y < P.b at hy'
  change y + v ∈ ball 0 P.r ∧ P.D (y + v) < P.b
  rw [mem_ball, dist_zero_right] at hy ⊢
  rw [map_add, hv, add_zero]
  exact ⟨(norm_add_le _ _).trans_lt ((add_lt_add_left hy _).trans_le hs), hy'⟩

def moveTest (q : smoothTests) (v : Euclidean3) : smoothTests :=
  ⟨fun y => q.val (y + v), (test_smooth q).comp (contDiff_id.add contDiff_const)⟩

lemma moveTest_grad (q : smoothTests) (y v : Euclidean3) :
    gradient (moveTest q v).val y = gradient q.val (y + v) := by
  change gradient (fun z => q.val (z + v)) y = _
  rw [gradient, gradient, fderiv_comp_add_right]

lemma moveTest_support {q : smoothTests} (hq : tsupport q.val ⊆ ball 0 r)
    {R : ℝ} (hs : r + ‖v‖ ≤ R) : tsupport (moveTest q (-v)).val ⊆ ball 0 R := by
  intro y hy
  have h : y + -v ∈ tsupport q.val := by
    by_contra hn
    refine (show y ∉ tsupport (moveTest q (-v)).val from ?_) hy
    apply notMem_tsupport_iff_eventuallyEq.mpr
    exact (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
      (show Continuous (fun t : Euclidean3 => t + -v) from continuous_id.add continuous_const).continuousAt
  have h' := hq h
  rw [mem_ball, dist_zero_right] at h' ⊢
  have hi := (norm_add_le (y + -v) v).trans_lt ((add_lt_add_left h' _).trans_le hs)
  simpa using hi

lemma cap_move_integral (hr : 0 < r) (hv : P.D v = 0) (hs : r + ‖v‖ ≤ P.r)
    {f : Euclidean3 → ℝ} (hz : ∀ y ∉ ball 0 r, f (y + v) = 0) :
    (∫ y in P.cap, f y) = ∫ y in (P.shrink hr).cap, f (y + v) := by
  rw [← (measurePreserving_add_right volume v).setIntegral_preimage_emb
    (Homeomorph.addRight v).measurableEmbedding f P.cap,
    ← integral_indicator (P.openCap.measurableSet.preimage
      (measurePreserving_add_right volume v).measurable),
    ← integral_indicator (P.shrink hr).openCap.measurableSet]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  by_cases hy : y ∈ (P.shrink hr).cap
  · rw [indicator_of_mem (show y ∈ (fun z => z + v) ⁻¹' P.cap from
      FlatRegion.translate hr hv hs hy), indicator_of_mem hy]
  · rw [indicator_of_notMem hy]
    by_cases ht : y + v ∈ P.cap
    · rw [indicator_of_mem (show y ∈ (fun z => z + v) ⁻¹' P.cap from ht)]
      apply hz
      intro hb
      apply hy
      refine ⟨hb, ?_⟩
      change P.D y < P.b
      have he : P.D (y + v) < P.b := ht.2
      rwa [map_add, hv, add_zero] at he
    · exact indicator_of_notMem ht _

variable {A : Euclidean3 → EndThree} {f : Euclidean3 → ℝ} {w : Euclidean3 → Euclidean3}

lemma LocalEquation.move (he : LocalEquation P A f w)
    (hr : 0 < r) (hv : P.D v = 0) (hs : r + ‖v‖ ≤ P.r) :
    LocalEquation (P.shrink hr) (fun y => A (y + v)) (fun y => f (y + v))
      (fun y => w (y + v)) := by
  intro q hq
  have h := he (moveTest q (-v)) (moveTest_support hq hs)
  have hg (y) : gradient (moveTest q (-v)).val (y + v) = gradient q.val y := by
    rw [moveTest_grad, add_neg_cancel_right]
  have ht (y) : (moveTest q (-v)).val (y + v) = q.val y := by simp [moveTest]
  rw [cap_move_integral hr hv hs (f := fun y => ⟪A y (w y),
    gradient (moveTest q (-v)).val y⟫_ℝ) (by
      intro y hy
      rw [hg, gradient_zero_off q (mt (@hq y) hy), inner_zero_right]),
    cap_move_integral hr hv hs (f := fun y => f y * (moveTest q (-v)).val y) (by
      intro y hy
      rw [ht, image_eq_zero_of_notMem_tsupport (mt (@hq y) hy), mul_zero])] at h
  simp only [hg, ht] at h
  exact h

def deltaQ {E : Type} [AddCommGroup E] [Module ℝ E] (h : ℝ) (v : Euclidean3)
    (g : Euclidean3 → E) (y : Euclidean3) := h⁻¹ • (g (y + h • v) - g y)

lemma deltaQ_apply (h : ℝ) (v y : Euclidean3) :
    deltaQ h v (fun z => A z (w z)) y =
      A y (deltaQ h v w y) + deltaQ h v A y (w (y + h • v)) := by
  simp only [deltaQ, map_smul, map_sub, smul_apply,
    sub_apply, ← smul_add]
  congr 1
  abel

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x v : Euclidean3}

def energySq {E : Type} [NormedAddCommGroup E] (U : Set Euclidean3) (f : Euclidean3 → E) :=
  ∫ y in U, ‖f y‖ ^ 2

lemma segment_bound (p : smoothTests) (y v : Euclidean3) :
    ‖p.val (y + v) - p.val y‖ ^ 2 ≤
      (∫ t in Ioc (0 : ℝ) 1, ‖gradient p.val (y + t • v)‖ ^ 2) * ‖v‖ ^ 2 := by
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩
  let g := fun t : ℝ => ‖gradient p.val (y + t • v)‖
  have hg : Continuous g :=
    ((grad_cont p).comp (continuous_const.add (continuous_id.smul continuous_const))).norm
  have hi := int_bounded (μ := volume) hg (isBounded_Ioc (0 : ℝ) 1)
  have hj := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le (continuous_id.pow 2).continuousOn
    isClosed_Ici (Eventually.of_forall fun t => show g t ∈ Ici 0 from norm_nonneg _) hi
    (int_bounded (hg.pow 2) (isBounded_Ioc _ _))
  have h := pow_le_pow_left₀ (norm_nonneg _) (move_point p y v) 2
  rw [integral_mul_const, mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_right hj (sq_nonneg _))

lemma square_shift (p : smoothTests) (v : Euclidean3) (hu : IsOpen U)
    (hb : Bornology.IsBounded V)
    (hs : ∀ y ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, y + t • v ∈ V) :
    energySq U (fun y => p.val (y + v) - p.val y) ≤ energySq V (gradient p.val) * ‖v‖ ^ 2 := by
  have hbu := hb.subset (show U ⊆ V from fun y hy => by
    simpa using hs y hy 0 (left_mem_Icc.mpr zero_le_one))
  let F := fun (y : Euclidean3) (t : ℝ) => ‖gradient p.val (y + t • v)‖ ^ 2
  have hc : Continuous (Function.uncurry F) :=
    (((grad_cont p).comp (show Continuous (fun z : Euclidean3 × ℝ => z.1 + z.2 • v)
      by fun_prop)).norm.pow 2)
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict U).prod (volume.restrict (Ioc 0 1))) := by
    rw [Measure.prod_restrict]
    exact int_bounded hc (hbu.prod (isBounded_Ioc _ _))
  have hp := (test_smooth p).continuous
  have he : energySq U (fun y => p.val (y + v) - p.val y) ≤
      ∫ y in U, (∫ t in Ioc (0 : ℝ) 1, F y t) * ‖v‖ ^ 2 :=
    setIntegral_mono_on (int_bounded (((hp.comp (continuous_id.add continuous_const)).sub
      hp).norm.pow 2) hbu) (hi.integral_prod_left.mul_const _) hu.measurableSet
        (fun y _ => segment_bound p y v)
  rw [integral_mul_const, integral_integral_swap hi] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have hc' := int_bounded (μ := volume) (continuous_const
    (y := energySq V (gradient p.val))) (isBounded_Ioc (0 : ℝ) 1)
  refine (setIntegral_mono_on hi.integral_prod_right hc' measurableSet_Ioc ?_).trans ?_
  · intro t ht
    exact shift_norm (int_bounded ((grad_cont p).norm.pow 2) hb) (fun _ => sq_nonneg _)
      (t • v) (fun y hy => hs y hy t ⟨ht.1.le, ht.2⟩)
  · simp [Real.volume_real_Ioc]

lemma square_delta (p : smoothTests) (h : ℝ) (v : Euclidean3) (hu : IsOpen U)
    (hb : Bornology.IsBounded V)
    (hs : ∀ y ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, y + t • h • v ∈ V) :
    energySq U (deltaQ h v p.val) ≤ energySq V (gradient p.val) * ‖v‖ ^ 2 := by
  by_cases hh : h = 0
  · subst h
    simp only [energySq, deltaQ, inv_zero, zero_smul, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero]
    exact mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  have he := square_shift p (h • v) hu hb hs
  rw [norm_smul, mul_pow] at he
  unfold energySq deltaQ
  simp only [norm_smul, mul_pow]
  rw [integral_const_mul, norm_inv]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq ?_
  unfold energySq
  have hn := norm_ne_zero_iff.mpr hh
  field_simp

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma energySq_norm {f : Euclidean3 → E} (hf : MemLp f 2 (volume.restrict U)) :
    energySq U f = ‖hf.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy, real_inner_self_eq_norm_sq]

lemma LTwoLimit.energy {p : ℕ → Euclidean3 → E} {f : Euclidean3 → E}
    (h : LTwoLimit U p f) (hp : ∀ n, MemLp (p n) 2 (volume.restrict U))
    (hf : MemLp f 2 (volume.restrict U)) :
    Tendsto (fun n => energySq U (p n)) atTop (𝓝 (energySq U f)) := by
  simp_rw [energySq_norm hf, fun n => energySq_norm (hp n)]
  exact ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' p hp f hf).mpr h).norm.pow 2

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x v : Euclidean3}

variable {E : Type} [NormedAddCommGroup E]

lemma mem_bounded (hu : IsOpen U) (hb : Bornology.IsBounded U)
    {f : Euclidean3 → E} (hf : Continuous f) : MemLp f 2 (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  obtain ⟨M, hm⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M ((ae_restrict_mem hu.measurableSet).mono
    fun y hy => hm y (subset_closure hy))

lemma mem_shift {f : Euclidean3 → E} (hf : MemLp f 2 (volume.restrict V))
    (ho : IsOpen V) (hs : MapsTo (fun y => y + v) U V) :
    MemLp (fun y => f (y + v)) 2 (volume.restrict U) :=
  (hf.comp_measurePreserving ((measurePreserving_add_right volume v).restrict_preimage
    ho.measurableSet)).mono_measure (Measure.restrict_mono
      (show U ⊆ (fun y => y + v) ⁻¹' V from hs) le_rfl)

variable [NormedSpace ℝ E]

lemma mem_delta {f : Euclidean3 → E} (hf : MemLp f 2 (volume.restrict V))
    (ho : IsOpen V) (hu : U ⊆ V) {h : ℝ} (hs : MapsTo (fun y => y + h • v) U V) :
    MemLp (deltaQ h v f) 2 (volume.restrict U) :=
  ((mem_shift hf ho hs).sub (hf.mono_measure (Measure.restrict_mono hu le_rfl))).const_smul h⁻¹

lemma LTwoLimit.delta {p : ℕ → Euclidean3 → E} {f : Euclidean3 → E}
    (hl : LTwoLimit V p f) (hp : ∀ n, Continuous (p n)) (hf : MemLp f 2 (volume.restrict V))
    (ho : IsOpen V) (hu : U ⊆ V) (huo : IsOpen U) (hb : Bornology.IsBounded U)
    {h : ℝ} (hs : MapsTo (fun y => y + h • v) U V) :
    LTwoLimit U (fun n => deltaQ h v (p n)) (deltaQ h v f) := by
  let q := fun n y => p n (y + h • v)
  have hm : ∀ n, MemLp (q n) 2 (volume.restrict U) :=
    fun n => mem_bounded huo hb ((hp n).comp (continuous_id.add continuous_const))
  have hn : ∀ n, MemLp (p n) 2 (volume.restrict U) := fun n => mem_bounded huo hb (hp n)
  have hg := mem_shift hf ho hs
  have hf' := hf.mono_measure (Measure.restrict_mono hu le_rfl)
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' q hm _ hg).mpr
    (hl.move (measurePreserving_add_right volume (h • v)) ho.measurableSet hs hp hf)
  have ht' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' p hn _ hf').mpr
    (hl.move (MeasurePreserving.id volume) ho.measurableSet hu hp hf)
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => deltaQ h v (p n))
    (fun n => ((hm n).sub (hn n)).const_smul h⁻¹) _ (mem_delta hf ho hu hs)).mp
      ((ht.sub ht').const_smul h⁻¹)

def deltaTest (h : ℝ) (v : Euclidean3) (q : smoothTests) : smoothTests :=
  h⁻¹ • (moveTest q (h • v) - q)

lemma deltaTest_gradient (h : ℝ) (v : Euclidean3) (q : smoothTests) :
    gradient (deltaTest h v q).val = deltaQ h v (gradient q.val) := by
  have he : moveTest q (h • v) - q = moveTest q (h • v) + (-1 : ℝ) • q := by
    rw [sub_eq_add_neg]
    congr 1
    apply Subtype.ext
    change -q.val = (-1 : ℝ) • q.val
    simp
  unfold deltaTest
  rw [he, grad_smul, grad_add, grad_smul, neg_smul, one_smul]
  funext y
  simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, moveTest_grad, deltaQ, sub_eq_add_neg]

variable {z : Euclidean3 → ℝ} {w : Euclidean3 → Euclidean3}

lemma FlatApprox.delta (ha : FlatApprox V z w) (ho : IsOpen V) (hu : U ⊆ V)
    (huo : IsOpen U) (hb : Bornology.IsBounded U)
    {h : ℝ} (hs : MapsTo (fun y => y + h • v) U V) :
    FlatApprox U (deltaQ h v z) (deltaQ h v w) := by
  obtain ⟨hz, hw, p, hp, hg⟩ := ha
  refine ⟨mem_delta hz ho hu hs, mem_delta hw ho hu hs, fun n => deltaTest h v (p n),
    hp.delta (fun n => (test_smooth (p n)).continuous) hz ho hu huo hb hs, ?_⟩
  simp_rw [deltaTest_gradient]
  exact hg.delta (fun n => grad_cont (p n)) hw ho hu huo hb hs

lemma FlatApprox.estimate (ha : FlatApprox V z w) (ho : IsOpen V)
    (hu : IsOpen U) (hb : Bornology.IsBounded V) {h : ℝ}
    (hs : ∀ y ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, y + t • h • v ∈ V) :
    energySq U (deltaQ h v z) ≤ energySq V w * ‖v‖ ^ 2 := by
  have hsub : U ⊆ V := fun y hy => by
    simpa using hs y hy 0 (left_mem_Icc.mpr zero_le_one)
  have hm : MapsTo (fun y => y + h • v) U V := fun y hy => by
    simpa using hs y hy 1 (right_mem_Icc.mpr zero_le_one)
  obtain ⟨hz, hw, p, hp, hg⟩ := ha
  have ht := hp.delta (fun n => (test_smooth (p n)).continuous) hz ho hsub hu (hb.subset hsub) hm
  exact le_of_tendsto_of_tendsto
    (ht.energy (fun n => mem_delta (mem_bounded ho hb (test_smooth (p n)).continuous)
      ho hsub hm) (mem_delta hz ho hsub hm))
    ((hg.energy (fun n => mem_bounded ho hb (grad_cont (p n))) hw).mul_const _)
    (Eventually.of_forall fun n => square_delta (p n) h v hu hb hs)

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x v : Euclidean3}

variable {P : FlatRegion} {r : ℝ} {B w : Euclidean3 → Euclidean3} {f z : Euclidean3 → ℝ}

def Balance (P : FlatRegion) (B : Euclidean3 → Euclidean3) (f : Euclidean3 → ℝ) : Prop :=
  MemLp B 2 (volume.restrict P.cap) ∧ MemLp f 2 (volume.restrict P.cap) ∧
    ∀ q : smoothTests, tsupport q.val ⊆ ball 0 P.r →
      (∫ y in P.cap, ⟪B y, gradient q.val y⟫_ℝ) = ∫ y in P.cap, f y * q.val y

lemma FlatProblem.balance {A : Euclidean3 → EndThree} (h : FlatProblem P A f z w) :
    Balance P (fun y => A y (w y)) f :=
  ⟨mem_matrix h.2.2.2.2.1.2.1 P.openCap P.bounded h.1.continuous,
    mem_bounded P.openCap P.bounded h.2.2.2.1.continuous, h.2.2.2.2.2⟩

lemma Balance.move (he : Balance P B f) (hr : 0 < r) (hv : P.D v = 0) (hs : r + ‖v‖ ≤ P.r) :
    Balance (P.shrink hr) (fun y => B (y + v)) (fun y => f (y + v)) := by
  have hm := FlatRegion.translate hr hv hs
  have h : LocalEquation P (fun _ => ContinuousLinearMap.id ℝ Euclidean3) f B := he.2.2
  exact ⟨mem_shift he.1 P.openCap hm, mem_shift he.2.1 P.openCap hm, h.move hr hv hs⟩

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma ltwo_inner {a b : Euclidean3 → E} (ha : MemLp a 2 (volume.restrict U))
    (hb : MemLp b 2 (volume.restrict U)) :
    ⟪ha.toLp a, hb.toLp b⟫_ℝ = ∫ y in U, ⟪a y, b y⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with y h k
  rw [h, k]

lemma integrable_pair {a b : Euclidean3 → E} (ha : MemLp a 2 (volume.restrict U))
    (hb : MemLp b 2 (volume.restrict U)) :
    IntegrableOn (fun y => ⟪a y, b y⟫_ℝ) U := by
  refine (L2.integrable_inner (𝕜 := ℝ) (ha.toLp a) (hb.toLp b)).congr ?_
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with y h k
  rw [h, k]

lemma LTwoLimit.pair {p : ℕ → Euclidean3 → E} {a b : Euclidean3 → E}
    (h : LTwoLimit U p b) (hp : ∀ n, MemLp (p n) 2 (volume.restrict U))
    (ha : MemLp a 2 (volume.restrict U)) (hb : MemLp b 2 (volume.restrict U)) :
    Tendsto (fun n => ∫ y in U, ⟪a y, p n y⟫_ℝ) atTop (𝓝 (∫ y in U, ⟪a y, b y⟫_ℝ)) := by
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' p hp b hb).mpr h
  have hl := (tendsto_const_nhds (x := ha.toLp a)).inner (𝕜 := ℝ) ht
  simp only [ltwo_inner] at hl
  exact hl

end

lemma Balance.diff {G : Euclidean3 → Euclidean3} {g : Euclidean3 → ℝ}
    (h : Balance P B f) (k : Balance P G g) (a : ℝ) :
    Balance P (a • (B - G)) (a • (f - g)) := by
  refine ⟨(h.1.sub k.1).const_smul a, (h.2.1.sub k.2.1).const_smul a, fun q hq => ?_⟩
  have hq' := mem_bounded P.openCap P.bounded (grad_cont q)
  have ht := mem_bounded P.openCap P.bounded (test_smooth q).continuous
  simp only [Pi.smul_apply, Pi.sub_apply, real_inner_smul_left, inner_sub_left,
    smul_eq_mul, mul_assoc, sub_mul]
  rw [integral_const_mul, integral_const_mul,
    integral_sub (integrable_pair h.1 hq') (integrable_pair k.1 hq'),
    integral_sub (show IntegrableOn (fun y => f y * q.val y) P.cap volume from h.2.1.integrable_mul ht)
      (show IntegrableOn (fun y => g y * q.val y) P.cap volume from k.2.1.integrable_mul ht),
    h.2.2 q hq, k.2.2 q hq]

lemma Balance.delta (he : Balance P B f) (hr : 0 < r) (hv : P.D v = 0)
    {h : ℝ} (hs : r + ‖h • v‖ ≤ P.r) :
    Balance (P.shrink hr) (deltaQ h v B) (deltaQ h v f) := by
  have ht := he.move hr (v := h • v) (by rw [map_smul, hv, smul_zero]) hs
  have hz := he.move hr (v := 0) (map_zero _) (by
    rw [norm_zero, add_zero]
    exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) hs)
  simp only [add_zero] at hz
  exact ht.diff hz h⁻¹

lemma FlatRegion.segment (hr : 0 < r) (hv : P.D v = 0)
    {h : ℝ} (hs : r + ‖h • v‖ ≤ P.r) :
    ∀ y ∈ (P.shrink hr).cap, ∀ t ∈ Icc (0 : ℝ) 1, y + t • h • v ∈ P.cap := by
  intro y hy t ht
  apply FlatRegion.translate hr (v := t • h • v) _ _ hy
  · rw [map_smul, map_smul, hv, smul_zero, smul_zero]
  · refine le_trans (add_le_add_right ?_ r) hs
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2

end Neumann
end


open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x v : Euclidean3}

variable {P : FlatRegion} {B w : Euclidean3 → Euclidean3} {f z : Euclidean3 → ℝ}

lemma bounded_weight {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Euclidean3 → E} (hg : MemLp g 2 (volume.restrict P.cap))
    {a : Euclidean3 → ℝ} (ha : Continuous a) :
    MemLp (fun y => a y • g y) 2 (volume.restrict P.cap) := by
  obtain ⟨C, hc⟩ := P.bounded.isCompact_closure.exists_bound_of_continuousOn ha.continuousOn
  refine hg.of_le_mul (c := C) (ha.aestronglyMeasurable.smul hg.1) ?_
  filter_upwards [ae_restrict_mem P.openCap.measurableSet] with y hy
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hc y (subset_closure hy)) (norm_nonneg _)

lemma bounded_inner (hg : MemLp B 2 (volume.restrict P.cap))
    {a : Euclidean3 → Euclidean3} (ha : Continuous a) :
    MemLp (fun y => ⟪B y, a y⟫_ℝ) 2 (volume.restrict P.cap) := by
  obtain ⟨C, hc⟩ := P.bounded.isCompact_closure.exists_bound_of_continuousOn ha.continuousOn
  refine hg.of_le_mul (c := C) (hg.1.inner ha.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem P.openCap.measurableSet] with y hy
  rw [real_inner_comm]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hc y (subset_closure hy)) (norm_nonneg _))

def testProduct (a q : smoothTests) : smoothTests :=
  ⟨fun y => a.val y * q.val y, (test_smooth a).mul (test_smooth q)⟩

lemma gradient_product (a q : smoothTests) (y : Euclidean3) :
    gradient (testProduct a q).val y =
      a.val y • gradient q.val y + q.val y • gradient a.val y := by
  apply ext_inner_right ℝ
  intro t
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_gradient_left,
    inner_gradient_left, inner_gradient_left]
  change fderiv ℝ (fun z => a.val z * q.val z) y t = _
  rw [fderiv_fun_mul ((test_smooth a).differentiable (by simp) y)
    ((test_smooth q).differentiable (by simp) y), add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]

def localizedLoad (a : smoothTests) (B : Euclidean3 → Euclidean3)
    (f : Euclidean3 → ℝ) (y : Euclidean3) :=
  a.val y * f y - ⟪B y, gradient a.val y⟫_ℝ

lemma Balance.localized_mem (he : Balance P B f) (a : smoothTests) :
    MemLp (localizedLoad a B f) 2 (volume.restrict P.cap) :=
  (bounded_weight he.2.1 (test_smooth a).continuous).sub (bounded_inner he.1 (grad_cont a))

lemma Balance.test (he : Balance P B f) (a : smoothTests)
    (hs : tsupport a.val ⊆ ball 0 P.r) (q : smoothTests) :
    (∫ y in P.cap, ⟪a.val y • B y, gradient q.val y⟫_ℝ) =
      ∫ y in P.cap, ⟪localizedLoad a B f y, q.val y⟫_ℝ := by
  have ht : tsupport (testProduct a q).val ⊆ ball 0 P.r :=
    tsupport_mul_subset_left.trans hs
  have hq := mem_bounded P.openCap P.bounded (test_smooth q).continuous
  have hi := integrable_pair he.1 (mem_bounded P.openCap P.bounded (grad_cont (testProduct a q)))
  have hj : IntegrableOn (fun y => f y * (testProduct a q).val y) P.cap := he.2.1.integrable_mul (mem_bounded P.openCap P.bounded
    (test_smooth (testProduct a q)).continuous)
  have hk := integrable_pair (bounded_weight he.1 (test_smooth a).continuous)
    (mem_bounded P.openCap P.bounded (grad_cont q))
  have hl := integrable_pair (he.localized_mem a) hq
  apply sub_eq_zero.mp
  rw [← integral_sub hk hl, ← sub_eq_zero.mpr (he.2.2 (testProduct a q) ht),
    ← integral_sub hi hj]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp only [gradient_product, inner_add_right, real_inner_smul_right, real_inner_smul_left,
    Real.inner_apply, localizedLoad]
  change _ = _ + _ - f y * (a.val y * q.val y)
  ring

theorem Balance.test_HOne (he : Balance P B f) (a : smoothTests)
    (hs : tsupport a.val ⊆ ball 0 P.r) (ha : FlatApprox P.cap z w) :
    (∫ y in P.cap, ⟪a.val y • B y, w y⟫_ℝ) =
      ∫ y in P.cap, ⟪localizedLoad a B f y, z y⟫_ℝ := by
  obtain ⟨hz, hw, p, hp, hg⟩ := ha
  have h₁ := hg.pair (fun n => mem_bounded P.openCap P.bounded (grad_cont (p n)))
    (bounded_weight he.1 (test_smooth a).continuous) hw
  have h₂ := hp.pair (fun n => mem_bounded P.openCap P.bounded (test_smooth (p n)).continuous)
    (he.localized_mem a) hz
  exact tendsto_nhds_unique (h₁.congr' (Eventually.of_forall fun n => he.test a hs (p n))) h₂

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x v : Euclidean3}

variable {ι : Type} {H K : Type} [NormedAddCommGroup H] [NormedAddCommGroup K]
    [InnerProductSpace ℝ H] [InnerProductSpace ℝ K]

def HilbertLimit (l : Filter ι) (p : ι → H) (x : H) :=
  ∀ t, Tendsto (fun n => ⟪p n, t⟫_ℝ) l (𝓝 ⟪x, t⟫_ℝ)

lemma bounded_hilbert [CompleteSpace H] (l : Ultrafilter ι) (p : ι → H) {C : ℝ}
    (hp : ∀ᶠ i in (l : Filter ι), ‖p i‖ ≤ C) : ∃ x, HilbertLimit l p x := by
  let J := InnerProductSpace.toDual ℝ H
  let u := fun i => StrongDual.toWeakDual (J (p i))
  have hm : WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ H) C ∈ l.map u := by
    rw [Ultrafilter.mem_map]
    change ∀ᶠ i in (l : Filter ι), J (p i) ∈ closedBall (0 : StrongDual ℝ H) C
    simpa only [mem_closedBall, dist_zero_right, J.norm_map] using hp
  obtain ⟨z, _, hz⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) C).ultrafilter_le_nhds'
    (l.map u) hm
  have h : Tendsto u (l : Filter ι) (𝓝 z) := hz
  refine ⟨J.symm z.toStrongDual, fun t => ?_⟩
  rw [show ⟪J.symm z.toStrongDual, t⟫_ℝ = z t from InnerProductSpace.toDual_symm_apply]
  exact ((WeakDual.eval_continuous t).continuousAt.tendsto.comp h)

lemma HilbertLimit.linear [CompleteSpace H] {l : Filter ι} {p : ι → H} {x : H}
    (h : HilbertLimit l p x) (f : H →L[ℝ] ℝ) :
    Tendsto (fun n => f (p n)) l (𝓝 (f x)) := by
  have ht := h ((InnerProductSpace.toDual ℝ H).symm f)
  simpa only [real_inner_comm ((InnerProductSpace.toDual ℝ H).symm f),
    InnerProductSpace.toDual_symm_apply] using ht

lemma hilbert_pair_closed [CompleteSpace H] [CompleteSpace K] {l : Filter ι} [l.NeBot]
    {p : ι → H} {q : ι → K} {x : H} {y : K} {S : Set (H × K)}
    (hs : IsClosed S) (hc : Convex ℝ S) (hp : HilbertLimit l p x) (hq : HilbertLimit l q y)
    (he : ∀ᶠ n in l, (p n, q n) ∈ S) : (x, y) ∈ S := by
  by_contra hn
  obtain ⟨f, a, ha, ht⟩ := geometric_hahn_banach_closed_point hc hs hn
  have hl := (hp.linear (f.comp (ContinuousLinearMap.inl ℝ H K))).add
    (hq.linear (f.comp (ContinuousLinearMap.inr ℝ H K)))
  have heq (u : H) (v : K) : f (u, (0 : K)) + f (0, v) = f (u, v) := by
    rw [← map_add]
    simp
  change Tendsto (fun i => f (p i, 0) + f (0, q i)) l (𝓝 (f (x, 0) + f (0, y))) at hl
  simp only [heq] at hl
  exact ht.not_ge (le_of_tendsto hl (he.mono fun i hi => (ha _ hi).le))

def jet (P : FlatRegion) (p : smoothTests) : SquareSpace P.cap × FieldSpace P.cap :=
  ((mem_bounded P.openCap P.bounded (test_smooth p).continuous).toLp _,
    (mem_bounded P.openCap P.bounded (grad_cont p)).toLp _)

lemma jet_convex (P : FlatRegion) : Convex ℝ (range (jet P)) := by
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ a b _ _ _
  refine ⟨a • p + b • q, Prod.ext ?_ ?_⟩
  · unfold jet
    simp only [Prod.fst_add, Prod.smul_fst, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ EventuallyEq.rfl
  · unfold jet
    simp only [Prod.snd_add, Prod.smul_snd, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Eventually.of_forall (fun y => by rw [grad_add, grad_smul, grad_smul])

lemma jet_closure {P : FlatRegion} (z : SquareSpace P.cap) (w : FieldSpace P.cap)
    (h : (z, w) ∈ closure (range (jet P))) : FlatApprox P.cap z w := by
  obtain ⟨g, hg, ht⟩ := mem_closure_iff_seq_limit.mp h
  choose p hp using hg
  have he : g = fun i => jet P (p i) := funext fun i => (hp i).symm
  rw [he] at ht
  have hz : Tendsto (fun n => (jet P (p n)).1) atTop (𝓝 z) :=
    (continuous_fst.tendsto (z, w)).comp ht
  have hw : Tendsto (fun n => (jet P (p n)).2) atTop (𝓝 w) :=
    (continuous_snd.tendsto (z, w)).comp ht
  exact ⟨Lp.memLp z, Lp.memLp w, p, ltLimit_of_lp hz (fun i =>
      (mem_bounded P.openCap P.bounded (test_smooth (p i)).continuous).coeFn_toLp),
    ltLimit_of_lp hw (fun i => (mem_bounded P.openCap P.bounded (grad_cont (p i))).coeFn_toLp)⟩

variable {P : FlatRegion} {z : Euclidean3 → ℝ} {w : Euclidean3 → Euclidean3}

lemma FlatApprox.in_graph (h : FlatApprox P.cap z w) :
    (h.1.toLp z, h.2.1.toLp w) ∈ closure (range (jet P)) := by
  obtain ⟨hz, hw, p, hp, hg⟩ := h
  exact mem_closure_iff_seq_limit.mpr ⟨fun i => jet P (p i), fun i => mem_range_self _,
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun i => (p i).val)
      (fun i => mem_bounded P.openCap P.bounded (test_smooth (p i)).continuous)
      z hz).mpr hp).prodMk_nhds
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun i => gradient (p i).val)
      (fun i => mem_bounded P.openCap P.bounded (grad_cont (p i)))
      w hw).mpr hg)⟩

def WeakTwo {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Set Euclidean3) (l : Filter ι) (p : ι → Euclidean3 → E) (x : Euclidean3 → E) :=
  ∀ g : Euclidean3 → E, MemLp g 2 (volume.restrict U) →
    Tendsto (fun n => ∫ y in U, ⟪p n y, g y⟫_ℝ) l (𝓝 (∫ y in U, ⟪x y, g y⟫_ℝ))

lemma weak_two_of_hilbert {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {l : Filter ι} {p : ι → Euclidean3 → E} {x : Lp E 2 (volume.restrict U)}
    (hp : ∀ i, MemLp (p i) 2 (volume.restrict U))
    (h : HilbertLimit l (fun i => (hp i).toLp _) x) : WeakTwo U l p x := by
  intro g hg
  have ht := h (hg.toLp _)
  have he : ⟪x, hg.toLp _⟫_ℝ = ∫ y in U, ⟪x y, g y⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with y hy
    rw [hy]
  simp only [he, ltwo_inner] at ht
  exact ht

lemma weak_two_select {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {p : ι → Euclidean3 → E} (l : Ultrafilter ι)
    (hp : ∀ i, MemLp (p i) 2 (volume.restrict U))
    {C : ℝ} (hb : ∀ i, energySq U (p i) ≤ C) :
    ∃ x, HilbertLimit l (fun i => (hp i).toLp _) x := by
  refine bounded_hilbert l _ (C := Real.sqrt C) (Eventually.of_forall fun i => ?_)
  have h := hb i
  rw [energySq_norm (hp i)] at h
  exact Real.le_sqrt_of_sq_le h

theorem weak_jet_select (l : Ultrafilter ι) {p : ι → Euclidean3 → ℝ}
    {q : ι → Euclidean3 → Euclidean3} (ha : ∀ i, FlatApprox P.cap (p i) (q i))
    {C M : ℝ} (hp : ∀ i, energySq P.cap (p i) ≤ C) (hq : ∀ i, energySq P.cap (q i) ≤ M) :
    ∃ u g, FlatApprox P.cap u g ∧ WeakTwo P.cap l p u ∧ WeakTwo P.cap l q g := by
  obtain ⟨u, hu⟩ := weak_two_select l (fun i => (ha i).1) hp
  obtain ⟨g, hg⟩ := weak_two_select l (fun i => (ha i).2.1) hq
  have hm := hilbert_pair_closed isClosed_closure (jet_convex P).closure hu hg
    (Eventually.of_forall fun i => (ha i).in_graph)
  exact ⟨u, g, jet_closure u g hm, weak_two_of_hilbert _ hu, weak_two_of_hilbert _ hg⟩

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x v : Euclidean3}

lemma young_quarter {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    x * y ≤ a / 4 * x ^ 2 + a⁻¹ * y ^ 2 := by
  apply le_of_mul_le_mul_left _ ha
  have h := sq_nonneg (a * x - 2 * y)
  rw [mul_add, ← mul_assoc a a⁻¹, mul_inv_cancel₀ ha.ne']
  linarith

lemma absorb_mixed {a : ℝ} (ha : 0 < a) (C M X R Z F : ℝ) (hc : 0 ≤ C) :
    a / 2 * X ^ 2 ≤ a * X ^ 2 - R * X - (F + 2 * C * (M * X + R)) * Z +
      (a⁻¹ + C) * R ^ 2 + (1 + 4 * a⁻¹ * C ^ 2 * M ^ 2 + C) * Z ^ 2 + F ^ 2 := by
  linarith only [young_quarter ha X R, young_quarter ha X (2 * C * M * Z),
    mul_nonneg hc (sq_nonneg (R - Z)), sq_nonneg (F - Z), sq_nonneg F, sq_nonneg Z]

lemma weighted_main {a t : ℝ} {A : EndThree} {w R : Euclidean3}
    (he : a * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    a * (t * ‖w‖) ^ 2 - ‖R‖ * (t * ‖w‖) ≤ ⟪(t * t) • (A w + R), w⟫_ℝ := by
  rw [real_inner_smul_left, inner_add_left]
  have h₁ : -⟪R, w⟫_ℝ ≤ ‖R‖ * ‖w‖ :=
    (neg_le_abs _).trans (by rw [← Real.norm_eq_abs]; exact norm_inner_le_norm _ _)
  have h₂ := mul_le_mul_of_nonneg_left he (sq_nonneg t)
  have h₃ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg t)
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ht.1 ht.2)
    (mul_nonneg (norm_nonneg R) (norm_nonneg w))
  linarith only [h₂, h₃, h₄]

lemma weighted_force {C M t f z : ℝ} {A : EndThree} {w R g : Euclidean3}
    (ht : t ∈ Icc (0 : ℝ) 1) (hg : ‖g‖ ≤ C) (hm : ‖A‖ ≤ M) :
    ⟪t * t * f - ⟪A w + R, (2 * t) • g⟫_ℝ, z⟫_ℝ ≤
      (‖f‖ + 2 * C * (M * (t * ‖w‖) + ‖R‖)) * ‖z‖ := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _))
  · rw [norm_mul, Real.norm_of_nonneg (mul_nonneg ht.1 ht.1)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left ht.1 ht.2).trans ht.2)
  · have hc := (norm_nonneg g).trans hg
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by norm_num) ht.1)]
    have h := (norm_add_le (A w) R).trans (add_le_add_left (A.le_of_opNorm_le hm w) _)
    refine (mul_le_mul h (mul_le_mul_of_nonneg_left hg (mul_nonneg (by norm_num) ht.1))
      (mul_nonneg (mul_nonneg (by norm_num) ht.1) (norm_nonneg _)) ((norm_nonneg _).trans h)).trans ?_
    have h' := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg R) ht.2)
      (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hc)
    linarith only [h']

lemma energy_point {C M a : ℝ} (ha : 0 < a) (η : smoothTests)
    {A : EndThree} {R w : Euclidean3} {z : ℝ} {B : Euclidean3 → Euclidean3}
    {f : Euclidean3 → ℝ} (hv : B x = A w + R) (he : a * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ)
    (ht : η.val x ∈ Icc (0 : ℝ) 1) (hg : ‖gradient η.val x‖ ≤ C) (hm : ‖A‖ ≤ M) :
    a / 2 * ‖η.val x • w‖ ^ 2 ≤
      (⟪(squared η).val x • B x, w⟫_ℝ - ⟪localizedLoad (squared η) B f x, z⟫_ℝ) +
      (a⁻¹ + C) * ‖R‖ ^ 2 + (1 + 4 * a⁻¹ * C ^ 2 * M ^ 2 + C) * ‖z‖ ^ 2 + ‖f x‖ ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg ht.1, localizedLoad, sq_gradient, hv]
  exact (absorb_mixed ha C M (η.val x * ‖w‖) ‖R‖ ‖z‖ ‖f x‖ ((norm_nonneg _).trans hg)).trans
    (add_le_add_left (add_le_add_left (add_le_add_left
      (sub_le_sub (weighted_main (R := R) he ht) (weighted_force (f := f x) (z := z) (w := w) (R := R) ht hg hm)) _) _) _)

variable {P : FlatRegion} {A : Euclidean3 → EndThree}
    {B R w : Euclidean3 → Euclidean3} {f z : Euclidean3 → ℝ}

lemma energy_integrable {E : Type} [NormedAddCommGroup E] {g : Euclidean3 → E}
    (h : MemLp g 2 (volume.restrict U)) : IntegrableOn (fun y => ‖g y‖ ^ 2) U :=
  (memLp_two_iff_integrable_sq_norm h.1).mp h

lemma energy_weight (hw : MemLp w 2 (volume.restrict P.cap)) (η : smoothTests)
    (hu : U ⊆ P.cap) (ho : IsOpen U) (hη : ∀ y ∈ U, η.val y = 1) :
    energySq U w ≤ energySq P.cap (fun y => η.val y • w y) := by
  have hi := energy_integrable (bounded_weight hw (test_smooth η).continuous)
  refine le_trans (le_of_eq ?_) (setIntegral_mono_set hi
    (Eventually.of_forall fun y => sq_nonneg _) (Eventually.of_forall fun _ hy => hu hy))
  apply setIntegral_congr_fun ho.measurableSet
  intro y hy
  simp only [hη y hy, one_smul]

set_option maxHeartbeats 600000 in
lemma Balance.energy (he : Balance P B f) (ha : FlatApprox P.cap z w)
    (η : smoothTests) (hs : tsupport η.val ⊆ ball 0 P.r)
    (hη : ∀ y, η.val y ∈ Icc (0 : ℝ) 1)
    {a C M : ℝ} (hp : 0 < a) (hc : ∀ y ∈ P.cap, ‖gradient η.val y‖ ≤ C)
    (hm : ∀ y ∈ P.cap, ‖A y‖ ≤ M)
    (hel : ∀ y ∈ P.cap, ∀ t : Euclidean3, a * ‖t‖ ^ 2 ≤ ⟪A y t, t⟫_ℝ)
    (hr : MemLp R 2 (volume.restrict P.cap)) (hb : ∀ y, B y = A y (w y) + R y) :
    a / 2 * energySq P.cap (fun y => η.val y • w y) ≤
      (a⁻¹ + C) * energySq P.cap R + (1 + 4 * a⁻¹ * C ^ 2 * M ^ 2 + C) *
        energySq P.cap z + energySq P.cap f := by
  have ht := he.test_HOne (squared η) (tsupport_mul_subset_left.trans hs) ha
  have h₁ := integrable_pair
    (bounded_weight he.1 (test_smooth (squared η)).continuous) ha.2.1
  have h₂ := integrable_pair (he.localized_mem (squared η)) ha.1
  have h₃ := (energy_integrable hr).const_mul (a⁻¹ + C)
  have h₄ := (energy_integrable ha.1).const_mul (1 + 4 * a⁻¹ * C ^ 2 * M ^ 2 + C)
  have h₅ := energy_integrable he.2.1
  have hi := (energy_integrable (bounded_weight ha.2.1 (test_smooth η).continuous)).const_mul (a / 2)
  have h := setIntegral_mono_on hi ((((h₁.sub h₂).add h₃).add h₄).add h₅)
    P.openCap.measurableSet (fun y hy => energy_point hp η (z := z y) (f := f) (hb y)
      (hel y hy (w y)) (hη y) (hc y hy) (hm y hy))
  rw [integral_add' (((h₁.sub h₂).add h₃).add h₄) h₅, integral_add' ((h₁.sub h₂).add h₃) h₄,
    integral_add' (h₁.sub h₂) h₃, integral_sub' h₁ h₂, ht, sub_self, zero_add,
    integral_const_mul, integral_const_mul, integral_const_mul] at h
  exact h

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x v : Euclidean3}

variable {P : FlatRegion} {A : Euclidean3 → EndThree} {r s h : ℝ}
    {B R w : Euclidean3 → Euclidean3} {f z : Euclidean3 → ℝ}

lemma FlatRegion.subset (hr : 0 < r) (hs : r ≤ P.r) :
    (P.shrink hr).cap ⊆ P.cap :=
  fun _ hy => ⟨ball_subset_ball hs hy.1, hy.2⟩

lemma smooth_delta_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Euclidean3 → E} (hg : ContDiff ℝ ∞ g) (R : ℝ) (v : Euclidean3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, ∀ y ∈ ball (0 : Euclidean3) R, y + h • v ∈ ball 0 R →
      ‖deltaQ h v g y‖ ≤ C := by
  obtain ⟨M, hm⟩ := (isCompact_closedBall (0 : Euclidean3) R).exists_bound_of_continuousOn
    (hg.fderiv_right (m := ∞) (by simp)).continuous.continuousOn
  refine ⟨|M| * ‖v‖, by positivity, fun h y hy ht => ?_⟩
  by_cases hh : h = 0
  · subst h
    simp only [deltaQ, inv_zero, zero_smul, norm_zero]
    positivity
  have he := (convex_ball (0 : Euclidean3) R).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hg.differentiable (by simp) y)
    (fun y hy => (hm y (ball_subset_closedBall hy)).trans (le_abs_self _)) hy ht
  rw [add_sub_cancel_left, norm_smul] at he
  rw [deltaQ, norm_smul, norm_inv]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ‖h‖⁻¹)).trans_eq ?_
  have hn := norm_ne_zero_iff.mpr hh
  field_simp

def commutatorQ (h : ℝ) (v : Euclidean3) (A : Euclidean3 → EndThree)
    (w : Euclidean3 → Euclidean3) (y : Euclidean3) := deltaQ h v A y (w (y + h • v))

lemma commutator_bound (ha : ContDiff ℝ ∞ A) (hw : MemLp w 2 (volume.restrict P.cap))
    (hr : 0 < r) (hv : P.D v = 0) :
    ∃ C : ℝ, ∀ h : ℝ, r + ‖h • v‖ ≤ P.r →
      MemLp (commutatorQ h v A w) 2 (volume.restrict (P.shrink hr).cap) ∧
      energySq (P.shrink hr).cap (commutatorQ h v A w) ≤ C := by
  obtain ⟨M, _, hM⟩ := smooth_delta_bound ha P.r v
  refine ⟨M ^ 2 * energySq P.cap w, fun h hs => ?_⟩
  have hm := FlatRegion.translate hr (v := h • v) (by rw [map_smul, hv, smul_zero]) hs
  have hu := P.subset hr ((le_add_of_nonneg_right (norm_nonneg _)).trans hs)
  have hg : Continuous (deltaQ h v A) :=
    (continuous_const (y := h⁻¹)).smul ((ha.continuous.comp
      (continuous_id.add (continuous_const (y := h • v)))).sub ha.continuous)
  have ht := mem_shift hw P.openCap hm
  have hi := mem_matrix ht (P.shrink hr).openCap (P.shrink hr).bounded hg
  refine ⟨hi, le_trans ?_ (mul_le_mul_of_nonneg_left
    (shift_norm (energy_integrable hw) (fun _ => sq_nonneg _) (h • v) hm) (sq_nonneg M))⟩
  rw [← integral_const_mul]
  apply setIntegral_mono_on (energy_integrable hi) ((energy_integrable ht).const_mul _)
    (P.shrink hr).openCap.measurableSet
  intro y hy
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((deltaQ h v A y).le_of_opNorm_le
    (hM h y (hu hy).1 (hm hy).1) _) _

lemma FlatRegion.cutoff (hs : 0 < s) (hr : s < P.r) :
    ∃ (η : smoothTests) (C : ℝ), 0 ≤ C ∧ tsupport η.val ⊆ ball 0 P.r ∧
      (∀ y, η.val y ∈ Icc (0 : ℝ) 1) ∧ (∀ y ∈ (P.shrink hs).cap, η.val y = 1) ∧
      ∀ y ∈ P.cap, ‖gradient η.val y‖ ≤ C := by
  let b : ContDiffBump (0 : Euclidean3) := ⟨s, (s + P.r) / 2, hs, by linarith⟩
  let η : smoothTests := ⟨b, b.contDiff⟩
  obtain ⟨C, hc⟩ := P.bounded.isCompact_closure.exists_bound_of_continuousOn
    (grad_cont η).continuousOn
  refine ⟨η, |C|, abs_nonneg _, ?_, fun _ => ⟨b.nonneg, b.le_one⟩,
    fun _ hy => b.one_of_mem_closedBall (ball_subset_closedBall hy.1),
    fun y hy => (hc y (subset_closure hy)).trans (le_abs_self _)⟩
  change tsupport (⇑b) ⊆ _
  rw [b.tsupport_eq]
  exact closedBall_subset_ball (show b.rOut < P.r by change (s + P.r) / 2 < P.r; linarith)

set_option maxHeartbeats 850000 in
theorem FlatProblem.tangential_energy (he : FlatProblem P A f z w) (hv : P.D v = 0)
    (hs : 0 < s) (hsr : s < r) (hr : r < P.r) :
    ∃ K : ℝ, ∀ h : ℝ, r + ‖h • v‖ ≤ P.r →
      energySq (P.shrink hs).cap (deltaQ h v w) ≤ K := by
  have hp := hs.trans hsr
  let Q := P.shrink hp
  have hq : Q.cap ⊆ P.cap := P.subset hp hr.le
  have ha := he.2.2.2.2.1
  obtain ⟨η, C, hc, ht, hη, hone, hg⟩ := Q.cutoff hs hsr
  obtain ⟨a, hpos, hell⟩ := he.2.2.1
  obtain ⟨M, hm⟩ := Q.bounded.isCompact_closure.exists_bound_of_continuousOn he.1.continuous.continuousOn
  obtain ⟨K, hk⟩ := commutator_bound he.1 ha.2.1 hp hv
  let b := 1 + 4 * a⁻¹ * C ^ 2 * M ^ 2 + C
  let p : smoothTests := ⟨f, he.2.2.2.1⟩
  refine ⟨((a⁻¹ + C) * K + b * (energySq P.cap w * ‖v‖ ^ 2) +
    energySq P.cap (gradient f) * ‖v‖ ^ 2) / (a / 2), fun h hh => ?_⟩
  have hs' := FlatRegion.segment hp hv hh
  have hd := ha.delta P.openCap hq Q.openCap Q.bounded (v := v) (h := h)
    (fun y hy => by simpa using hs' y hy 1 (right_mem_Icc.mpr zero_le_one))
  have hb := he.balance.delta hp hv hh
  have hw := hb.energy hd η ht hη hpos hg (fun y hy => hm y (subset_closure hy))
    (fun y hy => hell y (hq hy).1) (hk h hh).1 (fun y => deltaQ_apply h v y)
  rw [le_div_iff₀ (by positivity : 0 < a / 2), mul_comm]
  refine (mul_le_mul_of_nonneg_left (energy_weight hd.2.1 η (Q.subset hs hsr.le)
    (Q.shrink hs).openCap hone) (by positivity : 0 ≤ a / 2)).trans (hw.trans ?_)
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (hk h hh).2 (by positivity))
    (mul_le_mul_of_nonneg_left (ha.estimate P.openCap Q.openCap P.bounded hs')
      (by positivity))) (square_delta p h v Q.openCap P.bounded hs')

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x v : Euclidean3}

variable {P : FlatRegion} {A : Euclidean3 → EndThree}
    {z f : Euclidean3 → ℝ} {w : Euclidean3 → Euclidean3} {s r : ℝ}

lemma small_steps (v : Euclidean3) (h : r < s) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, r + ‖t • v‖ ≤ s := by
  have ht : Continuous (fun t : ℝ => r + ‖t • v‖) := by fun_prop
  have h0 : r + ‖(0 : ℝ) • v‖ < s := by simpa using h
  exact (ht.continuousWithinAt.eventually (gt_mem_nhds h0)).mono fun _ h' => h'.le

def rightLimit := Ultrafilter.of (𝓝[>] (0 : ℝ))

lemma rightLimit_le : (rightLimit : Filter ℝ) ≤ 𝓝[>] 0 :=
  Ultrafilter.of_le _

lemma weak_delta_select (ha : FlatApprox P.cap z w) (hv : P.D v = 0)
    (hs : 0 < s) (hsr : s < r) (hr : r < P.r)
    (hb : ∃ K : ℝ, ∀ h : ℝ, r + ‖h • v‖ ≤ P.r →
      energySq (P.shrink hs).cap (deltaQ h v w) ≤ K) :
    ∃ u g, FlatApprox (P.shrink hs).cap u g ∧
      WeakTwo (P.shrink hs).cap rightLimit (fun h => deltaQ h v z) u ∧
      WeakTwo (P.shrink hs).cap rightLimit (fun h => deltaQ h v w) g := by
  obtain ⟨K, hk⟩ := hb
  let H := fun t : ℝ => if r + ‖t • v‖ ≤ P.r then t else 0
  have hH (t : ℝ) : r + ‖H t • v‖ ≤ P.r := by
    unfold H
    split
    · assumption
    · simpa using hr.le
  have ht (t : ℝ) := FlatRegion.segment hs hv ((add_le_add_left hsr.le _).trans (hH t))
  let Q := P.shrink hs
  have h₀ (t) : energySq Q.cap (deltaQ (H t) v z) ≤ energySq P.cap w * ‖v‖ ^ 2 :=
    ha.estimate P.openCap Q.openCap P.bounded (ht t)
  have h₁ (t) : energySq Q.cap (deltaQ (H t) v w) ≤ K := hk _ (hH t)
  have h₂ (t) : FlatApprox Q.cap (deltaQ (H t) v z) (deltaQ (H t) v w) :=
    ha.delta P.openCap (P.subset hs (hsr.trans hr).le) Q.openCap Q.bounded
      (fun y hy => by simpa using ht t y hy 1 (right_mem_Icc.mpr zero_le_one))
  obtain ⟨u, g, h, hu, hg⟩ := weak_jet_select (P := Q) rightLimit h₂ h₀ h₁
  have hs' := (small_steps v hr).filter_mono rightLimit_le
  refine ⟨u, g, h, fun b hb => (hu b hb).congr' ?_, fun b hb => (hg b hb).congr' ?_⟩
  · filter_upwards [hs'] with t ht'
    simp only [Q, H, if_pos ht']
  · filter_upwards [hs'] with t ht'
    simp only [Q, H, if_pos ht']

theorem FlatProblem.select (he : FlatProblem P A f z w) (hv : P.D v = 0)
    (hs : 0 < s) (hr : s < P.r) :
    ∃ u g, FlatApprox (P.shrink hs).cap u g ∧
      WeakTwo (P.shrink hs).cap rightLimit (fun h => deltaQ h v z) u ∧
      WeakTwo (P.shrink hs).cap rightLimit (fun h => deltaQ h v w) g := by
  obtain ⟨r, hsr, hr'⟩ := exists_between hr
  exact weak_delta_select he.2.2.2.2.1 hv hs hsr hr' (he.tangential_energy hv hs hsr hr')

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x v : Euclidean3}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p g q : Euclidean3 → E} {P : FlatRegion} {s : ℝ}

lemma move_integral_pair (hp : MemLp p 2 (volume.restrict P.cap)) (hq : Continuous q)
    (hs : 0 < s) (hqs : tsupport q ⊆ ball 0 s) (hv : P.D v = 0)
    {h : ℝ} (ht : s + ‖h • v‖ ≤ P.r) :
    (∫ y in (P.shrink hs).cap, ⟪deltaQ h v p y, q y⟫_ℝ) =
      ∫ y in P.cap, ⟪p y, deltaQ h (-v) q y⟫_ℝ := by
  have hsub := P.subset hs ((le_add_of_nonneg_right (norm_nonneg _)).trans ht)
  have hm := FlatRegion.translate hs (v := h • v) (by rw [map_smul, hv, smul_zero]) ht
  have hi := mem_bounded (P.shrink hs).openCap (P.shrink hs).bounded hq
  have h₁ := integrable_pair (mem_shift hp P.openCap hm) hi
  have h₂ := integrable_pair (hp.mono_measure (Measure.restrict_mono hsub le_rfl)) hi
  have h₃ := integrable_pair hp (mem_bounded P.openCap P.bounded
    (hq.comp (continuous_id.add (continuous_const (y := h • (-v))))))
  have h₄ := integrable_pair hp (mem_bounded P.openCap P.bounded hq)
  have e₁ : (∫ y in P.cap, ⟪p y, q (y + h • (-v))⟫_ℝ) =
      ∫ y in (P.shrink hs).cap, ⟪p (y + h • v), q y⟫_ℝ := by
    rw [cap_move_integral hs (v := h • v) (by rw [map_smul, hv, smul_zero]) ht
      (f := fun y => ⟪p y, q (y + h • (-v))⟫_ℝ) (by
        intro y hy
        rw [smul_neg, add_neg_cancel_right, image_eq_zero_of_notMem_tsupport (mt (@hqs y) hy),
          inner_zero_right])]
    simp only [smul_neg, add_neg_cancel_right]
  have e₂ : (∫ y in P.cap, ⟪p y, q y⟫_ℝ) =
      ∫ y in (P.shrink hs).cap, ⟪p y, q y⟫_ℝ := by
    have h0 := cap_move_integral hs (v := 0) (map_zero P.D)
      (show s + ‖(0 : Euclidean3)‖ ≤ P.r by
        rw [norm_zero, add_zero]
        exact (le_add_of_nonneg_right (norm_nonneg _)).trans ht)
      (f := fun y => ⟪p y, q y⟫_ℝ) (by
        intro y hy
        rw [add_zero, image_eq_zero_of_notMem_tsupport (mt (@hqs y) hy), inner_zero_right])
    simpa only [add_zero] using h0
  simp only [deltaQ, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right]
  rw [integral_const_mul, integral_const_mul, integral_sub h₁ h₂]
  erw [integral_sub h₃ h₄]
  erw [e₁, e₂]

lemma smooth_pair_limit (hp : MemLp p 2 (volume.restrict P.cap))
    (hq : ContDiff ℝ ∞ q) (v : Euclidean3) :
    Tendsto (fun h => ∫ y in P.cap, ⟪p y, deltaQ h v q y⟫_ℝ) (𝓝[>] 0)
      (𝓝 (∫ y in P.cap, ⟪p y, fderiv ℝ q y v⟫_ℝ)) := by
  have : IsFiniteMeasure (volume.restrict P.cap) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact P.bounded.measure_lt_top⟩
  obtain ⟨M, _, hm⟩ := smooth_delta_bound hq (P.r + 1) v
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖p y‖ * M)
    (Eventually.of_forall fun h => ?_) ?_ ((hp.integrable (by norm_num)).norm.mul_const M)
    (Eventually.of_forall fun y => ?_)
  · have hc : Continuous (deltaQ h v q) :=
      (continuous_const (y := h⁻¹)).smul ((hq.continuous.comp
        (continuous_id.add (continuous_const (y := h • v)))).sub hq.continuous)
    exact hp.1.inner hc.aestronglyMeasurable
  · filter_upwards [small_steps v (show P.r < P.r + 1 by linarith)] with h hh
    filter_upwards [ae_restrict_mem P.openCap.measurableSet] with y hy
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (hm h y (ball_subset_ball (by linarith : P.r ≤ P.r + 1) hy.1) ?_) (norm_nonneg _))
    have h' := hy.1
    rw [mem_ball, dist_zero_right] at h' ⊢
    exact (norm_add_le _ _).trans_lt ((add_lt_add_left h' _).trans_le hh)
  · exact tendsto_const_nhds.inner
      (((hq.differentiable (by simp) y).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right)

def Along (P : FlatRegion) (v : Euclidean3) (p g : Euclidean3 → E) : Prop :=
  ∀ q : Euclidean3 → E, ContDiff ℝ ∞ q → tsupport q ⊆ ball 0 P.r →
    (∫ y in P.cap, ⟪g y, q y⟫_ℝ) = -(∫ y in P.cap, ⟪p y, fderiv ℝ q y v⟫_ℝ)

lemma WeakTwo.along (hs : 0 < s) (hr : s < P.r) (hv : P.D v = 0)
    (hp : MemLp p 2 (volume.restrict P.cap))
    (h : WeakTwo (P.shrink hs).cap rightLimit (fun t => deltaQ t v p) g) :
    Along (P.shrink hs) v p g := by
  intro q hq hqs
  have ht := h q (mem_bounded (P.shrink hs).openCap (P.shrink hs).bounded hq.continuous)
  have hl := (smooth_pair_limit hp hq (-v)).mono_left rightLimit_le
  have he : (∫ y in (P.shrink hs).cap, ⟪g y, q y⟫_ℝ) =
      ∫ y in P.cap, ⟪p y, fderiv ℝ q y (-v)⟫_ℝ := by
    refine tendsto_nhds_unique (ht.congr' ?_) hl
    filter_upwards [(small_steps v hr).filter_mono rightLimit_le] with t h'
    exact move_integral_pair hp hq.continuous hs hqs hv h'
  simp only [map_neg, inner_neg_right, integral_neg] at he
  rw [he]
  have h0 := cap_move_integral hs (v := 0) (map_zero P.D)
    (show s + ‖(0 : Euclidean3)‖ ≤ P.r by simpa using hr.le)
    (f := fun y => ⟪p y, fderiv ℝ q y v⟫_ℝ) (by
      intro y hy
      have hn : y ∉ tsupport (fun z => fderiv ℝ q z v) :=
        fun t => hy (hqs (tsupport_fderiv_apply_subset ℝ v t))
      have hzero := image_eq_zero_of_notMem_tsupport hn
      rw [add_zero, show fderiv ℝ q y v = 0 from hzero,
        inner_zero_right])
  simpa only [add_zero] using congrArg Neg.neg h0

theorem FlatProblem.tangential {A : Euclidean3 → EndThree}
    {f z : Euclidean3 → ℝ} {w : Euclidean3 → Euclidean3}
    (he : FlatProblem P A f z w) (hv : P.D v = 0) (hs : 0 < s) (hr : s < P.r) :
    ∃ u G, FlatApprox (P.shrink hs).cap u G ∧
      Along (P.shrink hs) v z u ∧ Along (P.shrink hs) v w G := by
  obtain ⟨u, G, ha, hu, hg⟩ := he.select hv hs hr
  exact ⟨u, G, ha, hu.along hs hr hv he.2.2.2.2.1.1, hg.along hs hr hv he.2.2.2.2.1.2.1⟩

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x v : Euclidean3}

variable {P : FlatRegion} {A : Euclidean3 → EndThree} {G w : Euclidean3 → Euclidean3}
    {f z : Euclidean3 → ℝ} {s : ℝ}

lemma partial_gradient (q : smoothTests) (v y : Euclidean3) :
    fderiv ℝ (gradient q.val) y v = gradient (partialTest q v).val y := by
  let L : StrongDual ℝ Euclidean3 →L[ℝ] Euclidean3 :=
    (InnerProductSpace.toDual ℝ Euclidean3).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd := ((test_smooth q).fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
  have ht := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v y)
  have hsym := (test_smooth q).contDiffAt (x := y) |>.isSymmSndFDerivAt (by
    simp
    exact WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞))))
  change fderiv ℝ (L ∘ fderiv ℝ q.val) y v =
    L (fderiv ℝ (fun z => fderiv ℝ q.val z v) y)
  rw [(L.hasFDerivAt.comp y hd.hasFDerivAt).fderiv, ht.fderiv, ContinuousLinearMap.comp_apply]
  apply congrArg L
  ext t
  simpa using hsym v t

lemma gradient_matrix_test (q : smoothTests) (ha : ContDiff ℝ ∞ A)
    (v y : Euclidean3) :
    fderiv ℝ (fun z => A z (gradient q.val z)) y v =
      A y (gradient (partialTest q v).val y) + fderiv ℝ A y v (gradient q.val y) := by
  have hg := contDiffOn_univ.mp (smooth_gradient isOpen_univ (test_smooth q).contDiffOn)
  rw [(((ha.differentiable (by simp) y).hasFDerivAt).clm_apply
    (hg.differentiable (by simp) y).hasFDerivAt).fderiv, add_apply,
    ContinuousLinearMap.comp_apply, partial_gradient]
  rfl

lemma matrix_test_support (A : Euclidean3 → EndThree) (q : smoothTests) :
    tsupport (fun y => A y (gradient q.val y)) ⊆ tsupport q.val := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro y hy
  by_contra hn
  apply hy
  simp only [gradient_zero_off q hn, map_zero]

def diffMatrix (A : Euclidean3 → EndThree) (v y : Euclidean3) :=
  transposeThree (fderiv ℝ A y v)

lemma diffMatrix_smooth (ha : ContDiff ℝ ∞ A) (v : Euclidean3) :
    ContDiff ℝ ∞ (diffMatrix A v) :=
  transposeThree.contDiff.comp ((ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

def diffFlux (A : Euclidean3 → EndThree) (v : Euclidean3)
    (w G : Euclidean3 → Euclidean3) (y : Euclidean3) :=
  A y (G y) + diffMatrix A v y (w y)

lemma along_matrix_integral (ha : ContDiff ℝ ∞ A)
    (hsym : ∀ y t b, ⟪A y t, b⟫_ℝ = ⟪t, A y b⟫_ℝ)
    (hw : MemLp w 2 (volume.restrict P.cap)) (hg : MemLp G 2 (volume.restrict P.cap))
    (hd : Along P v w G) (q : smoothTests) (hs : tsupport q.val ⊆ ball 0 P.r) :
    (∫ y in P.cap, ⟪diffFlux A v w G y, gradient q.val y⟫_ℝ) =
      -(∫ y in P.cap, ⟪A y (w y), gradient (partialTest q v).val y⟫_ℝ) := by
  have hq := contDiffOn_univ.mp (smooth_gradient isOpen_univ (test_smooth q).contDiffOn)
  have h := hd _ (ha.clm_apply hq) ((matrix_test_support A q).trans hs)
  have h₁ := integrable_pair (mem_matrix hg P.openCap P.bounded ha.continuous)
    (mem_bounded P.openCap P.bounded (grad_cont q))
  have h₂ := integrable_pair
    (mem_matrix hw P.openCap P.bounded (diffMatrix_smooth ha v).continuous)
    (mem_bounded P.openCap P.bounded (grad_cont q))
  have h₃ := integrable_pair (mem_matrix hw P.openCap P.bounded ha.continuous)
    (mem_bounded P.openCap P.bounded (grad_cont (partialTest q v)))
  have he (y) : ⟪w y, fderiv ℝ (fun z => A z (gradient q.val z)) y v⟫_ℝ =
      ⟪A y (w y), gradient (partialTest q v).val y⟫_ℝ +
      ⟪diffMatrix A v y (w y), gradient q.val y⟫_ℝ := by
    rw [gradient_matrix_test q ha, inner_add_right, ← hsym]
    exact congrArg (_ + ·) (ContinuousLinearMap.adjoint_inner_left (fderiv ℝ A y v)
      (gradient q.val y) (w y)).symm
  simp_rw [he, ← hsym] at h
  rw [integral_add h₃ h₂] at h
  simp only [diffFlux, inner_add_left]
  rw [integral_add h₁ h₂, h]
  abel

lemma smooth_along (hf : ContDiff ℝ ∞ f) (hv : P.D v = 0)
    (hs : 0 < s) (hr : s < P.r) :
    Along (P.shrink hs) v f (fun y => fderiv ℝ f y v) := by
  apply WeakTwo.along hs hr hv (mem_bounded P.openCap P.bounded hf.continuous)
  intro q hq
  have h := (smooth_pair_limit hq hf v).mono_left rightLimit_le
  simp only [Real.inner_apply, mul_comm (q _)] at h ⊢
  exact h

theorem FlatProblem.differentiated (he : FlatProblem P A f z w) (hv : P.D v = 0)
    (hs : 0 < s) (hr : s < P.r) :
    ∃ u G, FlatApprox (P.shrink hs).cap u G ∧
      Along (P.shrink hs) v z u ∧ Along (P.shrink hs) v w G ∧
      Balance (P.shrink hs) (diffFlux A v w G) (fun y => fderiv ℝ f y v) := by
  obtain ⟨u, g, ha, hu, hg⟩ := he.tangential hv hs hr
  let Q := P.shrink hs
  have hw := he.2.2.2.2.1.2.1.mono_measure (Measure.restrict_mono (P.subset hs hr.le) le_rfl)
  have hf := he.2.2.2.1
  let t : smoothTests := ⟨f, hf⟩
  refine ⟨u, g, ha, hu, hg, (mem_matrix ha.2.1 Q.openCap Q.bounded he.1.continuous).add
    (mem_matrix hw Q.openCap Q.bounded (diffMatrix_smooth he.1 v).continuous),
    mem_bounded Q.openCap Q.bounded (test_smooth (partialTest t v)).continuous, fun q hq => ?_⟩
  have ht := he.balance.move hs (v := 0) (map_zero _) (by simpa using hr.le)
  simp only [add_zero] at ht
  rw [along_matrix_integral he.1 he.2.1 hw ha.2.1 hg q hq,
    ht.2.2 (partialTest q v) ((tsupport_fderiv_apply_subset ℝ v).trans hq)]
  have h := smooth_along hf hv hs hr q.val (test_smooth q) hq
  simpa only [Real.inner_apply, mul_comm, partial_eq] using h.symm

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x v : Euclidean3}

variable {P : FlatRegion} {A : Euclidean3 → EndThree} {s r : ℝ} {n : ℕ}
    {w G F R : Euclidean3 → Euclidean3}

def DQBound (P : FlatRegion) (v : Euclidean3) (w : Euclidean3 → Euclidean3) :=
  ∀ ⦃s r : ℝ⦄ (hs : 0 < s), s < r → r < P.r →
    ∃ K : ℝ, ∀ h : ℝ, r + ‖h • v‖ ≤ P.r → energySq (P.shrink hs).cap (deltaQ h v w) ≤ K

def Tangential : ℕ → FlatRegion → (Euclidean3 → Euclidean3) → Prop
  | 0, Q, W => MemLp W 2 (volume.restrict Q.cap)
  | k + 1, Q, W => Tangential k Q W ∧ ∀ v, Q.D v = 0 → DQBound Q v W ∧
      ∀ ⦃s : ℝ⦄ (hs : 0 < s), s < Q.r →
        ∃ g, Along (Q.shrink hs) v W g ∧ Tangential k (Q.shrink hs) g

lemma Tangential.mem (h : Tangential n P w) : MemLp w 2 (volume.restrict P.cap) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1

lemma Tangential.smaller (h : Tangential n P w) (hs : 0 < s) (hr : s < P.r) :
    Tangential n (P.shrink hs) w := by
  induction n with
  | zero => exact h.mem.mono_measure (Measure.restrict_mono (P.subset hs hr.le) le_rfl)
  | succ n ih =>
    refine ⟨ih h.1, fun v hv => ⟨?_, fun t ht ht' => (h.2 v hv).2 ht (ht'.trans hr)⟩⟩
    intro a b ha hab hb
    obtain ⟨K, hk⟩ := (h.2 v hv).1 ha hab (hb.trans hr)
    exact ⟨K, fun t h' => hk t (h'.trans hr.le)⟩

lemma energy_add_bound (hw : MemLp w 2 (volume.restrict U))
    (hG : MemLp G 2 (volume.restrict U)) :
    energySq U (w + G) ≤ 2 * energySq U w + 2 * energySq U G := by
  rw [energySq_norm (hw.add hG), energySq_norm hw, energySq_norm hG, MemLp.toLp_add]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (hw.toLp w) (hG.toLp G)) 2).trans ?_
  linarith only [sq_nonneg (‖hw.toLp w‖ - ‖hG.toLp G‖)]

lemma delta_mem_cap (hw : MemLp w 2 (volume.restrict P.cap)) (hv : P.D v = 0)
    (hs : 0 < s) {h : ℝ} (hh : s + ‖h • v‖ ≤ P.r) :
    MemLp (deltaQ h v w) 2 (volume.restrict (P.shrink hs).cap) :=
  mem_delta hw P.openCap (P.subset hs ((le_add_of_nonneg_right (norm_nonneg _)).trans hh))
    (FlatRegion.translate hs (by rw [map_smul, hv, smul_zero]) hh)

lemma DQBound.add (hw : MemLp w 2 (volume.restrict P.cap))
    (hG : MemLp G 2 (volume.restrict P.cap)) (hv : P.D v = 0)
    (h : DQBound P v w) (k : DQBound P v G) : DQBound P v (w + G) := by
  intro s r hs hsr hr
  obtain ⟨C, hc⟩ := h hs hsr hr
  obtain ⟨M, hm⟩ := k hs hsr hr
  refine ⟨2 * C + 2 * M, fun t ht => ?_⟩
  have he : deltaQ t v (w + G) = deltaQ t v w + deltaQ t v G := by
    funext y
    simp only [deltaQ, Pi.add_apply, add_sub_add_comm, smul_add]
  rw [he]
  have ht' := (add_le_add_left hsr.le _).trans ht
  exact (energy_add_bound (delta_mem_cap hw hv hs ht') (delta_mem_cap hG hv hs ht')).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hc t ht) (by norm_num))
      (mul_le_mul_of_nonneg_left (hm t ht) (by norm_num)))

lemma energy_matrix_bound (ha : Continuous A) (P : FlatRegion) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Euclidean3 → Euclidean3, MemLp w 2 (volume.restrict P.cap) →
      energySq P.cap (fun y => A y (w y)) ≤ C * energySq P.cap w := by
  obtain ⟨M, hm⟩ := P.bounded.isCompact_closure.exists_bound_of_continuousOn ha.continuousOn
  refine ⟨M ^ 2, sq_nonneg _, fun w hw => ?_⟩
  unfold energySq
  rw [← integral_const_mul]
  apply setIntegral_mono_on (energy_integrable (mem_matrix hw P.openCap P.bounded ha))
    ((energy_integrable hw).const_mul _) P.openCap.measurableSet
  intro y hy
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((A y).le_of_opNorm_le (hm y (subset_closure hy)) _) _

lemma DQBound.matrix (hw : MemLp w 2 (volume.restrict P.cap))
    (hv : P.D v = 0) (h : DQBound P v w) (ha : ContDiff ℝ ∞ A) :
    DQBound P v (fun y => A y (w y)) := by
  intro s r hs hsr hr
  obtain ⟨C, hc⟩ := h hs hsr hr
  obtain ⟨M, hm⟩ := commutator_bound ha hw hs hv
  obtain ⟨K, hk, hK⟩ := energy_matrix_bound ha.continuous (P.shrink hs)
  refine ⟨2 * (K * C) + 2 * M, fun t ht => ?_⟩
  have ht' := (add_le_add_left hsr.le _).trans ht
  have hi := delta_mem_cap hw hv hs ht'
  have he : deltaQ t v (fun y => A y (w y)) =
      (fun y => A y (deltaQ t v w y)) + commutatorQ t v A w := funext (deltaQ_apply t v)
  rw [he]
  exact (energy_add_bound (mem_matrix hi (P.shrink hs).openCap (P.shrink hs).bounded ha.continuous)
    (hm t ht').1).trans (add_le_add
      (mul_le_mul_of_nonneg_left ((hK _ hi).trans (mul_le_mul_of_nonneg_left (hc t ht) hk))
        (by norm_num)) (mul_le_mul_of_nonneg_left (hm t ht').2 (by norm_num)))

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x v : Euclidean3}

variable {P : FlatRegion} {A : Euclidean3 → EndThree} {n : ℕ}
    {w G F R : Euclidean3 → Euclidean3}

lemma Along.add (h : Along P v w G) (k : Along P v R F)
    (hw : MemLp w 2 (volume.restrict P.cap)) (hg : MemLp G 2 (volume.restrict P.cap))
    (hr : MemLp R 2 (volume.restrict P.cap)) (hf : MemLp F 2 (volume.restrict P.cap)) :
    Along P v (w + R) (G + F) := by
  intro q hq hs
  have hq' := mem_bounded P.openCap P.bounded hq.continuous
  have hd := mem_bounded P.openCap P.bounded
    (((hq.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := v))).continuous)
  simp only [Pi.add_apply, inner_add_left]
  rw [integral_add (integrable_pair hg hq') (integrable_pair hf hq'),
    integral_add (integrable_pair hw hd) (integrable_pair hr hd), h _ hq hs, k _ hq hs]
  abel

lemma Tangential.add (h : Tangential n P w) (k : Tangential n P R) : Tangential n P (w + R) := by
  induction n generalizing P w R with
  | zero => exact h.mem.add k.mem
  | succ n ih =>
    refine ⟨ih h.1 k.1, fun v hv => ⟨(h.2 v hv).1.add h.mem k.mem hv (k.2 v hv).1, ?_⟩⟩
    intro s hs hr
    obtain ⟨g, hg, ht⟩ := (h.2 v hv).2 hs hr
    obtain ⟨f, hf, hu⟩ := (k.2 v hv).2 hs hr
    exact ⟨g + f, hg.add hf (h.smaller hs hr).mem ht.mem (k.smaller hs hr).mem hu.mem,
      ih ht hu⟩

lemma transpose_inner (A : EndThree) (v w : Euclidean3) :
    ⟪transposeThree A v, w⟫_ℝ = ⟪v, A w⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left A w v

lemma Along.transposed (h : Along P v w G) (hw : MemLp w 2 (volume.restrict P.cap))
    (hg : MemLp G 2 (volume.restrict P.cap)) (ha : ContDiff ℝ ∞ A) :
    Along P v (fun y => transposeThree (A y) (w y))
      ((fun y => transposeThree (A y) (G y)) + fun y => diffMatrix A v y (w y)) := by
  intro q hq hs
  have ht : tsupport (fun y => A y (q y)) ⊆ ball 0 P.r := by
    refine Subset.trans (closure_minimal ?_ (isClosed_tsupport q)) hs
    intro y hy
    by_contra hn
    apply hy
    simp only [image_eq_zero_of_notMem_tsupport hn, map_zero]
  have he := h _ (ha.clm_apply hq) ht
  have hd (y) : fderiv ℝ (fun a => A a (q a)) y v =
      A y (fderiv ℝ q y v) + fderiv ℝ A y v (q y) := by
    rw [(((ha.differentiable (by simp) y).hasFDerivAt).clm_apply
      (hq.differentiable (by simp) y).hasFDerivAt).fderiv, add_apply, ContinuousLinearMap.comp_apply]
    rfl
  have h₁ := integrable_pair hg (mem_bounded P.openCap P.bounded (ha.clm_apply hq).continuous)
  have h₂ := integrable_pair hw (mem_bounded P.openCap P.bounded
    (ha.clm_apply ((hq.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := v)))).continuous)
  have h₃ := integrable_pair hw (mem_bounded P.openCap P.bounded
    (((ha.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := v))).clm_apply hq).continuous)
  simp_rw [hd, inner_add_right] at he
  rw [integral_add h₂ h₃] at he
  simp only [Pi.add_apply, inner_add_left, diffMatrix, transpose_inner]
  rw [integral_add h₁ h₃, he]
  abel

lemma Tangential.matrix (h : Tangential n P w) (ha : ContDiff ℝ ∞ A) :
    Tangential n P (fun y => A y (w y)) := by
  induction n generalizing P w A with
  | zero => exact mem_matrix h.mem P.openCap P.bounded ha.continuous
  | succ n ih =>
    refine ⟨ih h.1 ha, fun v hv => ⟨(h.2 v hv).1.matrix h.mem hv ha, ?_⟩⟩
    intro s hs hr
    obtain ⟨g, hg, ht⟩ := (h.2 v hv).2 hs hr
    have hu := Tangential.smaller (n := n) h.1 hs hr
    let B := fun y => transposeThree (A y)
    have hb : ContDiff ℝ ∞ B := transposeThree.contDiff.comp ha
    have he := hg.transposed hu.mem ht.mem hb
    have heq (y) : transposeThree (B y) = A y := ContinuousLinearMap.adjoint_adjoint _
    simp only [heq] at he
    exact ⟨_, he, (ih ht ha).add (ih hu (diffMatrix_smooth hb v))⟩

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x v : Euclidean3}

variable {P : FlatRegion} {A : Euclidean3 → EndThree} {s r : ℝ} {n : ℕ}
    {w G F R : Euclidean3 → Euclidean3} {z f : Euclidean3 → ℝ}

def WithFlux (P : FlatRegion) (A : Euclidean3 → EndThree) (f z : Euclidean3 → ℝ)
    (w R : Euclidean3 → Euclidean3) :=
  ContDiff ℝ ∞ A ∧ (∀ y v t, ⟪A y v, t⟫_ℝ = ⟪v, A y t⟫_ℝ) ∧
    EllipticOn A (ball 0 P.r) ∧ ContDiff ℝ ∞ f ∧ FlatApprox P.cap z w ∧
    Balance P (fun y => A y (w y) + R y) f

lemma flux_difference (A : Euclidean3 → EndThree) (w R : Euclidean3 → Euclidean3)
    (h : ℝ) (v y : Euclidean3) :
    deltaQ h v (fun z => A z (w z) + R z) y =
    A y (deltaQ h v w y) + (commutatorQ h v A w + deltaQ h v R) y := by
  rw [Pi.add_apply, ← add_assoc, show A y (deltaQ h v w y) + commutatorQ h v A w y =
    deltaQ h v (fun z => A z (w z)) y from (deltaQ_apply h v y).symm]
  simp only [deltaQ, add_sub_add_comm, smul_add]

set_option maxHeartbeats 850000 in
lemma WithFlux.bound (he : WithFlux P A f z w R) (hv : P.D v = 0)
    (hR : MemLp R 2 (volume.restrict P.cap)) (hD : DQBound P v R) :
    DQBound P v w := by
  intro s r hs hsr hr
  obtain ⟨t, hst, htr⟩ := exists_between hsr
  have hp := hs.trans hst
  let Q := P.shrink hp
  have hq : Q.cap ⊆ P.cap := P.subset hp (htr.trans hr).le
  have ha := he.2.2.2.2.1
  obtain ⟨η, C, hc, ht, hη, hone, hg⟩ := Q.cutoff hs hst
  obtain ⟨a, hpos, hell⟩ := he.2.2.1
  obtain ⟨M, hm⟩ := Q.bounded.isCompact_closure.exists_bound_of_continuousOn he.1.continuous.continuousOn
  obtain ⟨K, hk⟩ := commutator_bound he.1 ha.2.1 hp hv
  obtain ⟨D, hd⟩ := hD hp htr hr
  let b := 1 + 4 * a⁻¹ * C ^ 2 * M ^ 2 + C
  let p : smoothTests := ⟨f, he.2.2.2.1⟩
  refine ⟨((a⁻¹ + C) * (2 * K + 2 * D) + b * (energySq P.cap w * ‖v‖ ^ 2) +
    energySq P.cap (gradient f) * ‖v‖ ^ 2) / (a / 2), fun h hh => ?_⟩
  have hh' := (add_le_add_left htr.le _).trans hh
  have hs' := FlatRegion.segment hp hv hh'
  have hd' := ha.delta P.openCap hq Q.openCap Q.bounded (v := v) (h := h)
    (fun y hy => by simpa using hs' y hy 1 (right_mem_Icc.mpr zero_le_one))
  have hb := he.2.2.2.2.2.delta hp hv hh'
  have hi := delta_mem_cap hR hv hp hh'
  have hw := hb.energy hd' η ht hη hpos hg (fun y hy => hm y (subset_closure hy))
    (fun y hy => hell y (hq hy).1) ((hk h hh').1.add hi) (flux_difference A w R h v)
  rw [le_div_iff₀ (by positivity : 0 < a / 2), mul_comm]
  refine (mul_le_mul_of_nonneg_left (energy_weight hd'.2.1 η (Q.subset hs hst.le)
    (Q.shrink hs).openCap hone) (by positivity : 0 ≤ a / 2)).trans (hw.trans ?_)
  have hsum := (energy_add_bound (hk h hh').1 hi).trans (add_le_add
    (mul_le_mul_of_nonneg_left (hk h hh').2 (by norm_num))
    (mul_le_mul_of_nonneg_left (hd h hh) (by norm_num)))
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hsum (by positivity))
    (mul_le_mul_of_nonneg_left (ha.estimate P.openCap Q.openCap P.bounded hs')
      (by positivity))) (square_delta p h v Q.openCap P.bounded hs')

lemma WithFlux.next (he : WithFlux P A f z w R) (hv : P.D v = 0)
    (hs : 0 < s) (hr : s < P.r) {u : Euclidean3 → ℝ}
    (hu : FlatApprox (P.shrink hs).cap u G) (hg : Along (P.shrink hs) v w G)
    (hR : MemLp R 2 (volume.restrict P.cap)) (hF : MemLp F 2 (volume.restrict (P.shrink hs).cap))
    (hRF : Along (P.shrink hs) v R F) :
    WithFlux (P.shrink hs) A (fun y => fderiv ℝ f y v) u G
      ((fun y => diffMatrix A v y (w y)) + F) := by
  let Q := P.shrink hs
  have hw := he.2.2.2.2.1.2.1.mono_measure (Measure.restrict_mono (P.subset hs hr.le) le_rfl)
  have hi := hR.mono_measure (Measure.restrict_mono (P.subset hs hr.le) le_rfl)
  have hf := he.2.2.2.1
  have hdf : ContDiff ℝ ∞ (fun y => fderiv ℝ f y v) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  obtain ⟨a, ha, hel⟩ := he.2.2.1
  have h₁ := mem_matrix hu.2.1 Q.openCap Q.bounded he.1.continuous
  have h₂ := mem_matrix hw Q.openCap Q.bounded (diffMatrix_smooth he.1 v).continuous
  have h₃ := mem_matrix hw Q.openCap Q.bounded he.1.continuous
  refine ⟨he.1, he.2.1, ⟨a, ha, fun y hy => hel y (ball_subset_ball hr.le hy)⟩,
    hdf, hu, h₁.add (h₂.add hF), mem_bounded Q.openCap Q.bounded hdf.continuous, fun q hq => ?_⟩
  have ht := he.2.2.2.2.2.move hs (v := 0) (map_zero _) (by simpa using hr.le)
  simp only [add_zero] at ht
  have ht' := ht.2.2 (partialTest q v) ((tsupport_fderiv_apply_subset ℝ v).trans hq)
  have hq' := mem_bounded Q.openCap Q.bounded (grad_cont q)
  have hd := mem_bounded Q.openCap Q.bounded (grad_cont (partialTest q v))
  have heq := hRF _ (contDiffOn_univ.mp (smooth_gradient isOpen_univ (test_smooth q).contDiffOn))
    (show tsupport (gradient q.val) ⊆ ball 0 Q.r from by
      refine Subset.trans (closure_minimal ?_ (isClosed_tsupport q.val)) hq
      intro y hy
      exact of_not_not fun hn => hy (gradient_zero_off q hn))
  simp_rw [partial_gradient] at heq
  simp only [inner_add_left] at ht'
  rw [integral_add (integrable_pair h₃ hd) (integrable_pair hi hd)] at ht'
  have hf' := smooth_along hf hv hs hr q.val (test_smooth q) hq
  have he' : (∫ y in Q.cap, fderiv ℝ f y v * q.val y) =
      -(∫ y in Q.cap, f y * (partialTest q v).val y) := by
    simpa only [Real.inner_apply, mul_comm, partial_eq] using hf'
  have hm : MemLp (diffFlux A v w G) 2 (volume.restrict Q.cap) := h₁.add h₂
  simp only [Pi.add_apply, ← add_assoc]
  change (∫ y in Q.cap, ⟪diffFlux A v w G y + F y, gradient q.val y⟫_ℝ) = _
  simp_rw [inner_add_left]
  rw [integral_add (integrable_pair hm hq') (integrable_pair hF hq'),
    along_matrix_integral he.1 he.2.1 hw hu.2.1 hg q hq, heq, he', ← ht']
  abel

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace

noncomputable section
namespace Neumann

variable {Ω U V : Set Euclidean3} {x v : Euclidean3}

variable {P : FlatRegion} {A : Euclidean3 → EndThree} {s : ℝ} {n : ℕ}
    {w G R : Euclidean3 → Euclidean3} {z f : Euclidean3 → ℝ}

def TangentHOne : ℕ → FlatRegion → (Euclidean3 → ℝ) → (Euclidean3 → Euclidean3) → Prop
  | 0, Q, u, W => FlatApprox Q.cap u W
  | k + 1, Q, u, W => FlatApprox Q.cap u W ∧ ∀ v, Q.D v = 0 →
      ∀ ⦃r : ℝ⦄ (hr : 0 < r), r < Q.r →
        ∃ p g, Along (Q.shrink hr) v u p ∧ Along (Q.shrink hr) v W g ∧
          TangentHOne k (Q.shrink hr) p g

lemma WithFlux.step (he : WithFlux P A f z w R) (hw : Tangential n P w)
    (hR : Tangential (n + 1) P R) (hv : P.D v = 0)
    (hs : 0 < s) (hr : s < P.r) :
    ∃ u G B, Along (P.shrink hs) v z u ∧ Along (P.shrink hs) v w G ∧
      WithFlux (P.shrink hs) A (fun y => fderiv ℝ f y v) u G B ∧
      Tangential n (P.shrink hs) B := by
  obtain ⟨r, hsr, hr'⟩ := exists_between hr
  have ha := he.2.2.2.2.1
  have hb := he.bound hv hR.mem (hR.2 v hv).1
  obtain ⟨u, G, hk, hu, hg⟩ := weak_delta_select ha hv hs hsr hr' (hb hs hsr hr')
  obtain ⟨F, hF, hf⟩ := (hR.2 v hv).2 hs hr
  have hG := hg.along hs hr hv ha.2.1
  exact ⟨u, G, _, hu.along hs hr hv ha.1, hG, he.next hv hs hr hk hG hR.mem hf.mem hF,
    ((hw.smaller hs hr).matrix (diffMatrix_smooth he.1 v)).add hf⟩

theorem WithFlux.iterate (he : WithFlux P A f z w R) (hR : Tangential n P R) :
    Tangential n P w ∧ TangentHOne n P z w := by
  induction n generalizing P z w R f with
  | zero => exact ⟨he.2.2.2.2.1.2.1, he.2.2.2.2.1⟩
  | succ n ih =>
    have hw := (ih he hR.1).1
    have hstep (v : Euclidean3) (hv : P.D v = 0) {s : ℝ} (hs : 0 < s) (hr : s < P.r) :
        ∃ u G, Along (P.shrink hs) v z u ∧ Along (P.shrink hs) v w G ∧
          Tangential n (P.shrink hs) G ∧ TangentHOne n (P.shrink hs) u G := by
      obtain ⟨u, G, B, hu, hg, h, hb⟩ := he.step hw hR hv hs hr
      exact ⟨u, G, hu, hg, ih h hb⟩
    refine ⟨⟨hw, fun v hv => ⟨he.bound hv hR.mem (hR.2 v hv).1, ?_⟩⟩,
      he.2.2.2.2.1, fun v hv => ?_⟩
    · intro s hs hr
      obtain ⟨_, G, _, hg, ht, _⟩ := hstep v hv hs hr
      exact ⟨G, hg, ht⟩
    · intro s hs hr
      obtain ⟨u, G, hu, hg, _, ht⟩ := hstep v hv hs hr
      exact ⟨u, G, hu, hg, ht⟩

lemma tangent_zero (n : ℕ) (P : FlatRegion) : Tangential n P 0 := by
  induction n generalizing P with
  | zero => exact MemLp.zero
  | succ n ih =>
    refine ⟨ih P, fun v _ => ⟨?_, ?_⟩⟩
    · intro s r hs _ _
      exact ⟨0, fun h _ => by simp [energySq, deltaQ]⟩
    · intro s hs _
      exact ⟨0, fun q _ _ => by simp, ih _⟩

theorem FlatProblem.all_tangential (he : FlatProblem P A f z w) (n : ℕ) :
    Tangential n P w ∧ TangentHOne n P z w := by
  have h : WithFlux P A f z w 0 := by
    refine ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, ?_⟩
    simpa only [Pi.zero_apply, add_zero] using he.balance
  exact h.iterate (tangent_zero n P)

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace
noncomputable section
namespace Neumann

variable {P Q : FlatRegion} {v t d : Euclidean3} {s : ℝ} {n k : ℕ}
    {u g a b f z : Euclidean3 → ℝ} {w G : Euclidean3 → Euclidean3}
    {A : Euclidean3 → EndThree}

def CapDeriv (P : FlatRegion) (v : Euclidean3) (u g : Euclidean3 → ℝ) : Prop :=
  ∀ q : smoothTests, tsupport q.val ⊆ P.cap →
    (∫ y in P.cap, g y * q.val y) = -(∫ y in P.cap, u y * (partialTest q v).val y)

def SqCap (P : FlatRegion) (u : Euclidean3 → ℝ) := MemLp u 2 (volume.restrict P.cap)

lemma SqCap.pair (h : SqCap P u) (q : smoothTests) :
    IntegrableOn (fun y => u y * q.val y) P.cap :=
  MemLp.integrable_mul h (mem_bounded P.openCap P.bounded (test_smooth q).continuous)

lemma SqCap.mul (h : SqCap P u) (ha : ContDiff ℝ ∞ a) : SqCap P (a * u) := by
  obtain ⟨C, hc⟩ := P.bounded.isCompact_closure.exists_bound_of_continuousOn ha.continuous.continuousOn
  refine MemLp.of_le_mul h (c := C) (ha.continuous.aestronglyMeasurable.mul h.1) ?_
  filter_upwards [ae_restrict_mem P.openCap.measurableSet] with y hy
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (hc _ (subset_closure hy)) (norm_nonneg _)

lemma CapDeriv.smaller (h : CapDeriv P v u g) (hs : Q.cap ⊆ P.cap) :
    CapDeriv Q v u g := by
  intro q hq
  have e (a : Euclidean3 → ℝ) (p : smoothTests) (hp : tsupport p.val ⊆ Q.cap) :
      (∫ y in Q.cap, a y * p.val y) = ∫ y in P.cap, a y * p.val y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact fun y hy => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (mt (@hp y) (mt (@hs y) hy)))
    · exact fun y hy => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (mt (@hp y) hy))
  rw [e g q hq, e u _ ((tsupport_fderiv_apply_subset ℝ v).trans hq), h q (hq.trans hs)]

lemma cap_ibp (P : FlatRegion) (p q : smoothTests)
    (hs : tsupport q.val ⊆ P.cap) (v : Euclidean3) :
    (∫ y in P.cap, p.val y * (partialTest q v).val y) =
    -(∫ y in P.cap, (partialTest p v).val y * q.val y) := by
  have hq : HasCompactSupport q.val :=
    P.bounded.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) (hs.trans subset_closure)
  have hq' : HasCompactSupport (partialTest q v).val := hq.fderiv_apply ℝ v
  have hi (f g : smoothTests) (hg : HasCompactSupport g.val) :
      Integrable (fun y => f.val y * g.val y) := by
    exact ((test_smooth f).continuous.mul (test_smooth g).continuous).integrable_of_hasCompactSupport
      hg.mul_left
  have he (f g : smoothTests) (hg : tsupport g.val ⊆ P.cap) :
      (∫ y in P.cap, f.val y * g.val y) = ∫ y, f.val y * g.val y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    exact fun y hy => mul_eq_zero_of_right _
      (image_eq_zero_of_notMem_tsupport (mt (@hg y) hy))
  rw [he p _ ((tsupport_fderiv_apply_subset ℝ v).trans hs), he _ q hs]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := p.val) (g := q.val) (v := v)
    (hi (partialTest p v) q hq) (hi p (partialTest q v) hq') (hi p q hq)
    (fun y _ => (test_smooth p).differentiable (by simp) y)
    (fun y _ => (test_smooth q).differentiable (by simp) y)


lemma FlatApprox.capDeriv (h : FlatApprox P.cap z w) (v : Euclidean3) :
    CapDeriv P v z (fun y => ⟪w y, v⟫_ℝ) := by
  obtain ⟨hz, hw, p, hp, hg⟩ := h
  intro q hq
  have hl := hp.pair (fun i => mem_bounded P.openCap P.bounded (test_smooth (p i)).continuous)
    (mem_bounded P.openCap P.bounded (test_smooth (partialTest q v)).continuous) hz
  have hr := hg.pair (a := fun y => q.val y • v) (fun i => mem_bounded P.openCap P.bounded (grad_cont (p i)))
    (mem_bounded P.openCap P.bounded ((test_smooth q).continuous.smul (continuous_const (y := v)))) hw
  simp only [Real.inner_apply, mul_comm ((partialTest q v).val _)] at hl
  simp only [real_inner_smul_left, mul_comm (q.val _)] at hr
  simp_rw [show ∀ y : Euclidean3, ⟪v, y⟫_ℝ = ⟪y, v⟫_ℝ from fun y => real_inner_comm _ _, inner_gradient_left] at hr
  refine tendsto_nhds_unique hr (hl.neg.congr fun i => ?_)
  rw [cap_ibp P _ _ hq, neg_neg]
  rfl

lemma Along.component (h : Along P v w G) (t : Euclidean3) :
    CapDeriv P v (fun y => ⟪w y, t⟫_ℝ) (fun y => ⟪G y, t⟫_ℝ) := by
  intro q hq
  have hs : tsupport (fun y => q.val y • t) ⊆ ball 0 P.r := by
    refine Subset.trans (closure_minimal ?_ (isClosed_tsupport q.val)) (hq.trans inter_subset_left)
    intro y hy
    by_contra hn
    exact hy (by simp [image_eq_zero_of_notMem_tsupport hn])
  have he := h (fun y => q.val y • t) ((test_smooth q).smul contDiff_const) hs
  have eq (y) : fderiv ℝ (fun x => q.val x • t) y v = (partialTest q v).val y • t := by
    rw [(((test_smooth q).differentiable (by simp) y).hasFDerivAt.smul_const t).fderiv]
    rfl
  simpa only [eq, real_inner_smul_right, mul_comm (q.val _), mul_comm ((partialTest q v).val _)] using he

lemma CapDeriv.swap (h : CapDeriv P v u g) (k : CapDeriv P t u a)
    (l : CapDeriv P t g b) : CapDeriv P v a b := by
  intro q hq
  have e (y) : (partialTest (partialTest q t) v).val y = (partialTest (partialTest q v) t).val y := by
    have hd := ((test_smooth q).fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
    have hs := (test_smooth q).contDiffAt (x := y) |>.isSymmSndFDerivAt (by
      simp
      exact WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞))))
    change fderiv ℝ (fun z => fderiv ℝ q.val z t) y v = fderiv ℝ (fun z => fderiv ℝ q.val z v) y t
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) t y)).fderiv,
      (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v y)).fderiv]
    simpa using hs v t
  rw [l q hq, h _ ((tsupport_fderiv_apply_subset ℝ t).trans hq),
    k _ ((tsupport_fderiv_apply_subset ℝ v).trans hq)]
  simp_rw [e]

lemma CapDeriv.add (h : CapDeriv P v u g) (l : CapDeriv P v a b)
    (hu : SqCap P u) (hg : SqCap P g) (ha : SqCap P a) (hb : SqCap P b) :
    CapDeriv P v (u + a) (g + b) := by
  intro q hq
  simp only [Pi.add_apply, add_mul]
  rw [integral_add (hg.pair q) (hb.pair q), integral_add (hu.pair _) (ha.pair _), h q hq, l q hq]
  abel

lemma CapDeriv.mul (h : CapDeriv P v u g) (hu : SqCap P u) (hg : SqCap P g)
    (ha : ContDiff ℝ ∞ a) :
    CapDeriv P v (a * u) (a * g + (fun y => fderiv ℝ a y v) * u) := by
  intro q hq
  let p : smoothTests := ⟨fun y => a y * q.val y, ha.mul (test_smooth q)⟩
  let r : smoothTests := ⟨a, ha⟩
  have he := h p (tsupport_mul_subset_right.trans hq)
  have eq (y) : u y * (partialTest p v).val y =
      (a * u) y * (partialTest q v).val y + ((partialTest r v).val * u) y * q.val y := by
    change u y * fderiv ℝ (fun x => a x * q.val x) y v = _
    rw [fderiv_fun_mul (ha.differentiable (by simp) y) ((test_smooth q).differentiable (by simp) y),
      add_apply, smul_apply, smul_apply]
    simp only [partial_eq, Pi.mul_apply, smul_eq_mul, r]
    ring
  have h' := (hu.mul (test_smooth (partialTest r v))).pair q
  simp_rw [eq, show ∀ y, g y * p.val y = (a * g) y * q.val y from fun y => by simp [p]; ring] at he
  rw [integral_add ((hu.mul ha).pair _) h'] at he
  simp only [Pi.add_apply, add_mul]
  erw [integral_add ((hg.mul ha).pair q) h', he]
  abel

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace
noncomputable section
namespace Neumann

variable {P Q : FlatRegion} {v t d : Euclidean3} {s : ℝ} {n k : ℕ}
    {u g a b f z : Euclidean3 → ℝ} {w G : Euclidean3 → Euclidean3}
    {A : Euclidean3 → EndThree}

def Jets (P : FlatRegion) : List (Set Euclidean3) → (Euclidean3 → ℝ) → Prop
  | [], u => SqCap P u
  | S :: L, u => Jets P L u ∧ ∀ v ∈ S, ∃ g, CapDeriv P v u g ∧ Jets P L g

variable {L : List (Set Euclidean3)}

lemma Jets.sq (h : Jets P L u) : SqCap P u := by
  induction L with
  | nil => exact h
  | cons _ _ ih => exact ih h.1

lemma Jets.smooth (h : ContDiff ℝ ∞ u) : Jets P L u := by
  induction L generalizing u with
  | nil => exact mem_bounded P.openCap P.bounded h.continuous
  | cons S L ih =>
    let p : smoothTests := ⟨u, h⟩
    refine ⟨ih h, fun v _ => ⟨_, ?_, ih (test_smooth (partialTest p v))⟩⟩
    intro q hq
    rw [cap_ibp P p q hq, neg_neg]

lemma Jets.add (h : Jets P L u) (l : Jets P L a) : Jets P L (u + a) := by
  induction L generalizing u a with
  | nil => exact MemLp.add h.sq l.sq
  | cons S L ih =>
    refine ⟨ih h.1 l.1, fun v hv => ?_⟩
    obtain ⟨g, hg, h'⟩ := h.2 v hv
    obtain ⟨b, hb, l'⟩ := l.2 v hv
    exact ⟨_, hg.add hb h.sq h'.sq l.sq l'.sq, ih h' l'⟩

lemma Jets.mul (h : Jets P L u) (ha : ContDiff ℝ ∞ a) : Jets P L (a * u) := by
  induction L generalizing u a with
  | nil => exact h.sq.mul ha
  | cons S L ih =>
    refine ⟨ih h.1 ha, fun v hv => ?_⟩
    obtain ⟨g, hg, h'⟩ := h.2 v hv
    exact ⟨_, hg.mul h.sq h'.sq ha, (ih h' ha).add
      (ih h.1 ((ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const))⟩

lemma Jets.sub (h : Jets P L u) (l : Jets P L a) : Jets P L (u - a) := by
  rw [sub_eq_add_neg]
  exact h.add (by simpa only [Pi.mul_def, neg_one_mul, Pi.neg_def] using l.mul (contDiff_const (c := (-1 : ℝ))))

lemma Jets.sum {ι : Type} {p : ι → Euclidean3 → ℝ} (s : Finset ι)
    (h : ∀ i, Jets P L (p i)) : Jets P L (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact smooth contDiff_const
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

lemma Jets.congr (h : Jets P L u) (he : EqOn u a P.cap) : Jets P L a := by
  have ht : u =ᵐ[volume.restrict P.cap] a :=
    (ae_restrict_mem P.openCap.measurableSet).mono fun _ hy => he hy
  induction L with
  | nil => exact MemLp.ae_eq ht h.sq
  | cons S L ih =>
    refine ⟨ih h.1, fun v hv => ?_⟩
    obtain ⟨g, hg, h'⟩ := h.2 v hv
    refine ⟨g, fun q hq => ?_, h'⟩
    rw [hg q hq]
    exact congrArg Neg.neg (integral_congr_ae (ht.mul (EventuallyEq.rfl)))

def mixedDirs (P : FlatRegion) (n : ℕ) : ℕ → List (Set Euclidean3)
  | 0 => List.replicate n univ
  | k + 1 => {v | P.D v = 0} :: mixedDirs P n k

def Mixed (P : FlatRegion) (n k : ℕ) (u : Euclidean3 → ℝ) := Jets P (mixedDirs P n k) u

lemma Tangential.mixed (h : Tangential k P w) (hs : 0 < s) (hr : s < P.r) (v : Euclidean3) :
    Mixed (P.shrink hs) 0 k (fun y => ⟪w y, v⟫_ℝ) := by
  induction k generalizing w P with
  | zero => exact (h.smaller hs hr).mem.inner_const v
  | succ k ih =>
    refine ⟨ih h.1 hr, fun t ht => ?_⟩
    obtain ⟨r, hsr, hr'⟩ := exists_between hr
    have hp := hs.trans hsr
    obtain ⟨g, hg, h'⟩ := (h.2 t ht).2 hp hr'
    exact ⟨_, (hg.component v).smaller ((P.shrink hp).subset hs hsr.le), ih (P := P.shrink hp) h' hsr⟩

lemma CapDeriv.combine (h : CapDeriv P t u a) (l : CapDeriv P d u b)
    (hu : SqCap P u) (ha : SqCap P a) (hb : SqCap P b) (c : ℝ) :
    CapDeriv P (t + c • d) u (a + (fun _ => c) * b) := by
  intro q hq
  simp only [Pi.add_apply, Pi.mul_apply, add_mul, mul_assoc]
  rw [integral_add (ha.pair q) ((hb.pair q).const_mul c), integral_const_mul, h q hq, l q hq]
  have e (y) : u y * (partialTest q (t + c • d)).val y =
      u y * (partialTest q t).val y + c * (u y * (partialTest q d).val y) := by
    simp only [partial_eq, map_add, map_smul, smul_eq_mul]
    ring
  simp_rw [e]
  rw [integral_add (hu.pair _) ((hu.pair _).const_mul c), integral_const_mul]
  ring

lemma Mixed.upgrade (hd : P.D d = 1) (h : Mixed P n (k+1) u)
    (hg : CapDeriv P d u g) (l : Mixed P n k g) : Mixed P (n+1) k u := by
  induction k generalizing u g with
  | zero =>
    unfold Mixed
    rw [mixedDirs, List.replicate_succ]
    refine ⟨h.1, fun v _ => ?_⟩
    have ht : P.D (v - P.D v • d) = 0 := by simp [hd]
    obtain ⟨a, ha, h'⟩ := h.2 _ ht
    have e := ha.combine hg (Jets.sq h.1) h'.sq (Jets.sq l) (P.D v)
    rw [sub_add_cancel] at e
    exact ⟨_, e, h'.add (Jets.mul l contDiff_const)⟩
  | succ k ih =>
    refine ⟨ih h.1 hg l.1, fun v hv => ?_⟩
    obtain ⟨a, ha, h'⟩ := h.2 v hv
    obtain ⟨b, hb, l'⟩ := l.2 v hv
    exact ⟨_, ha, ih h' (hg.swap ha hb) l'⟩

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace
noncomputable section
namespace Neumann

variable {P Q : FlatRegion} {v t d : Euclidean3} {s : ℝ} {n k : ℕ}
    {u g a b f z : Euclidean3 → ℝ} {w G : Euclidean3 → Euclidean3}
    {A : Euclidean3 → EndThree}

variable {L : List (Set Euclidean3)}

lemma Jets.dotField (h : ∀ v : Euclidean3, Jets P L (fun y => ⟪w y, v⟫_ℝ))
    (ha : ContDiff ℝ ∞ G) : Jets P L (fun y => ⟪w y, G y⟫_ℝ) := by
  let e := stdOrthonormalBasis ℝ Euclidean3
  have hb (i) := (h (e i)).mul ((contDiff_const (c := e i)).inner ℝ ha)
  apply (Jets.sum Finset.univ hb).congr
  intro y _
  simp only [Finset.sum_apply, Pi.mul_apply]
  rw [← e.sum_inner_mul_inner]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma normal_split (hd : ∀ x, ⟪d, x⟫_ℝ = P.D x) (m : Euclidean3) (q : smoothTests)
    (x y : Euclidean3) :
    let e := stdOrthonormalBasis ℝ Euclidean3
    ⟪x, gradient q.val y⟫_ℝ = ⟪x, d⟫_ℝ * (partialTest q m).val y +
      ∑ i, ⟪x, e i⟫_ℝ * (partialTest q (e i - P.D (e i) • m)).val y := by
  intro e
  have he (i) : (partialTest q (e i - P.D (e i) • m)).val y =
      ⟪e i, gradient q.val y⟫_ℝ - ⟪e i, d⟫_ℝ * (partialTest q m).val y := by
    rw [real_inner_comm _ (e i), real_inner_comm d (e i), inner_gradient_left, hd]
    simp only [partial_eq, map_sub, map_smul, smul_eq_mul]
  simp_rw [he, mul_sub, ← mul_assoc]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, e.sum_inner_mul_inner, e.sum_inner_mul_inner]
  ring

set_option maxHeartbeats 750000 in
lemma Balance.normal (h : Balance P w f) (hf : ContDiff ℝ ∞ f)
    (hd : ∀ x, ⟪d, x⟫_ℝ = P.D x) {m : Euclidean3} (hm : P.D m = 1)
    (hw : ∀ v, Mixed P n (k+1) (fun y => ⟪w y, v⟫_ℝ)) :
    ∃ g, CapDeriv P m (fun y => ⟪w y, d⟫_ℝ) g ∧ Mixed P n k g := by
  let e := stdOrthonormalBasis ℝ Euclidean3
  let t := fun i => e i - P.D (e i) • m
  have ht (i) : P.D (t i) = 0 := by simp [t, hm]
  choose b hb hb' using fun i => (hw (e i)).2 (t i) (ht i)
  have hj := Jets.sum Finset.univ hb'
  have hj' : Jets P (mixedDirs P n k) (-f) := Jets.smooth hf.neg
  refine ⟨_, ?_, hj'.sub hj⟩
  intro q hq
  have hi (i) := ((hb' i).sq.pair q)
  have hi' (i) := (Jets.sq (hw (e i))).pair (partialTest q (t i))
  have hq' := (Jets.sq (hw d)).pair (partialTest q m)
  have he := h.2.2 q (hq.trans inter_subset_left)
  simp_rw [normal_split hd m q] at he
  change (∫ y in P.cap, ⟪w y, d⟫_ℝ * (partialTest q m).val y +
    ∑ i, ⟪w y, e i⟫_ℝ * (partialTest q (t i)).val y) = _ at he
  rw [integral_add hq' (integrable_finsetSum _ (fun i _ => hi' i)),
    integral_finsetSum _ (fun i _ => hi' i)] at he
  simp only [Pi.sub_apply, Finset.sum_apply, sub_mul, Finset.sum_mul]
  rw [integral_sub (hj'.sq.pair q) (integrable_finsetSum _ (fun i _ => hi i)),
    integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [fun i => hb i q hq, Pi.neg_apply, neg_mul, integral_neg, Finset.sum_neg_distrib]
  rw [← he]
  abel

lemma reciprocal_field (ha : ContDiff ℝ ∞ a) (hs : 0 < s) (hr : s < P.r)
    (hp : ∀ y ∈ ball (0 : Euclidean3) P.r, 0 < a y) :
    ∃ b : Euclidean3 → ℝ, ContDiff ℝ ∞ b ∧ ∀ y ∈ (P.shrink hs).cap, b y * a y = 1 := by
  obtain ⟨η, _, _, he, _, hone, _⟩ := P.cutoff hs hr
  refine ⟨_, smooth_piece (test_smooth η) he isOpen_ball
    (ha.contDiffOn.inv (fun y hy => (hp y hy).ne')), fun y hy => ?_⟩
  simp only [hone y hy, one_mul]
  exact inv_mul_cancel₀ (hp y (ball_subset_ball hr.le hy.1)).ne'

set_option maxHeartbeats 600000 in
lemma recover_component (ha : ContDiff ℝ ∞ A)
    (hsym : ∀ y t b, ⟪A y t, b⟫_ℝ = ⟪t, A y b⟫_ℝ)
    (hd : ∀ x, ⟪d, x⟫_ℝ = P.D x) {m : Euclidean3} (hm : P.D m = 1)
    (ht : ∀ v, P.D v = 0 → Jets P L (fun y => ⟪w y, v⟫_ℝ))
    (hf : Jets P L (fun y => ⟪A y (w y), d⟫_ℝ))
    (hb : ContDiff ℝ ∞ b) (hi : ∀ y ∈ P.cap, b y * ⟪A y d, d⟫_ℝ = 1)
    (v : Euclidean3) : Jets P L (fun y => ⟪w y, v⟫_ℝ) := by
  let W := fun y => w y - ⟪w y, m⟫_ℝ • d
  have hW (t) : Jets P L (fun y => ⟪W y, t⟫_ℝ) := by
    apply (ht (t - P.D t • m) (by simp [hm])).congr
    intro y _
    simp only [W, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hd]
    ring
  have hG := Jets.dotField hW (ha.clm_apply (contDiff_const (c := d)))
  have hM : Jets P L (fun y => ⟪w y, m⟫_ℝ) := by
    apply ((hf.sub hG).mul hb).congr
    intro y hy
    simp only [Pi.mul_apply, Pi.sub_apply, W, map_sub, map_smul, inner_sub_left, real_inner_smul_left,
      ← hsym]
    have e := hi y hy
    linear_combination ⟪w y, m⟫_ℝ * e
  apply ((hW v).add (hM.mul (contDiff_const (c := ⟪d, v⟫_ℝ)))).congr
  intro y _
  simp only [Pi.add_apply, Pi.mul_apply, W, inner_sub_left, real_inner_smul_left]
  ring

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace
noncomputable section
namespace Neumann

variable {P Q : FlatRegion} {v t d : Euclidean3} {s : ℝ} {n k : ℕ}
    {u g a b f z : Euclidean3 → ℝ} {w G : Euclidean3 → Euclidean3}
    {A : Euclidean3 → EndThree}

lemma FlatProblem.mixed_boundary (h : FlatProblem P A f z w) (hs : 0 < s) (hr : s < P.r)
    {m : Euclidean3} (hm : P.D m = 1) (n k : ℕ) (v : Euclidean3) :
    Mixed (P.shrink hs) n k (fun y => ⟪w y, v⟫_ℝ) := by
  induction n generalizing k v with
  | zero => exact (h.all_tangential k).1.mixed hs hr v
  | succ n ih =>
    let Q := P.shrink hs
    let d := (InnerProductSpace.toDual ℝ Euclidean3).symm P.D
    have hd (x) : ⟪d, x⟫_ℝ = Q.D x := InnerProductSpace.toDual_symm_apply
    have hv : d ≠ 0 := by
      intro he
      have h' : ⟪d, m⟫_ℝ = 1 := (hd m).trans hm
      simp [he] at h'
    obtain ⟨c, hc, hell⟩ := h.2.2.1
    have hp (y) (hy : y ∈ ball (0 : Euclidean3) P.r) : 0 < ⟪A y d, d⟫_ℝ :=
      lt_of_lt_of_le (mul_pos hc (pow_pos (norm_pos_iff.mpr hv) 2)) (hell y hy d)
    obtain ⟨b, hb, hi⟩ := reciprocal_field
      ((h.1.clm_apply (contDiff_const (c := d))).inner ℝ contDiff_const) hs hr hp
    have hw (t : Euclidean3) : Mixed Q n (k+1) (fun y => ⟪A y (w y), t⟫_ℝ) := by
      simp_rw [h.2.1]
      exact Jets.dotField (ih (k+1)) (h.1.clm_apply contDiff_const)
    have he : Balance Q (fun y => A y (w y)) f := by
      have hh := h.balance.move hs (v := 0) (map_zero _) (by simpa using hr.le)
      simpa only [add_zero] using hh
    obtain ⟨g, hg, hg'⟩ := he.normal h.2.2.2.1 hd hm hw
    refine recover_component h.1 h.2.1 hd hm ?_ ((hw d).upgrade hm hg hg') hb hi v
    intro t ht
    obtain ⟨a, ha, ha'⟩ := (ih (k+1) m).2 t ht
    have hz (x) := (h.2.2.2.2.1.capDeriv x).smaller (P.subset hs hr.le)
    exact (ih (k+1) t).upgrade hm ((hz m).swap (hz t) ha) ha'

def AllJets (P : FlatRegion) (u : Euclidean3 → ℝ) :=
  ∀ n : ℕ, Jets P (List.replicate n univ) u

lemma FlatProblem.components (h : FlatProblem P A f z w) (hs : 0 < s) (hr : s < P.r)
    (v : Euclidean3) : AllJets (P.shrink hs) (fun y => ⟪w y, v⟫_ℝ) := by
  intro n
  rcases P.shape with ⟨hd, _⟩ | ⟨hd, _⟩
  · have e (j) : mixedDirs (P.shrink hs) 0 j = List.replicate j univ := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [mixedDirs, ih, List.replicate_succ]
        simp [FlatRegion.shrink, hd]
    rw [← e]
    exact (h.all_tangential n).1.mixed hs hr v
  · obtain ⟨m, hm⟩ := hd 1
    exact h.mixed_boundary hs hr hm n 0 v

theorem FlatProblem.all_mixed (h : FlatProblem P A f z w) (hs : 0 < s) (hr : s < P.r) :
    AllJets (P.shrink hs) z := by
  intro n
  induction n with
  | zero => exact h.2.2.2.2.1.1.mono_measure (Measure.restrict_mono (P.subset hs hr.le) le_rfl)
  | succ n ih =>
    rw [List.replicate_succ]
    exact ⟨ih, fun v _ => ⟨_, (h.2.2.2.2.1.capDeriv v).smaller (P.subset hs hr.le),
      h.components hs hr v n⟩⟩

lemma AllJets.sq (h : AllJets P u) : SqCap P u := (h 0).sq

lemma CapDeriv.unique (h : CapDeriv P v u g) (l : CapDeriv P v u a)
    (hg : SqCap P g) (ha : SqCap P a) : g =ᵐ[volume.restrict P.cap] a := by
  have : IsFiniteMeasure (volume.restrict P.cap) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact P.bounded.measure_lt_top⟩
  have hi : IntegrableOn (g - a) P.cap := (MemLp.sub hg ha).integrable (by norm_num)
  suffices hzero : ∀ᵐ y ∂volume, y ∈ P.cap → (g - a) y = 0 by
    filter_upwards [(ae_restrict_iff' P.openCap.measurableSet).mpr hzero] with y hy
    exact sub_eq_zero.mp hy
  apply P.openCap.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn
  intro q hq _ hs
  let t : smoothTests := ⟨q, hq⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := P.cap)]
  · simp only [Pi.sub_apply, smul_eq_mul, sub_mul, mul_comm (q _)]
    exact (integral_sub (hg.pair t) (ha.pair t)).trans
      (sub_eq_zero.mpr ((h t hs).trans (l t hs).symm))
  · intro y hy
    rw [image_eq_zero_of_notMem_tsupport (mt (@hs y) hy), zero_smul]

lemma AllJets.next (h : AllJets P u) (v : Euclidean3) :
    ∃ g, CapDeriv P v u g ∧ AllJets P g := by
  have e (n : ℕ) : ∃ g, CapDeriv P v u g ∧ Jets P (List.replicate n univ) g := by
    have l := h (n+1)
    rw [List.replicate_succ] at l
    exact l.2 v (mem_univ _)
  obtain ⟨g, hg, hg'⟩ := e 0
  refine ⟨g, hg, fun n => ?_⟩
  obtain ⟨a, ha, ha'⟩ := e (n+1)
  rw [List.replicate_succ] at ha'
  have he := ha.unique hg ha'.sq hg'.sq
  have aux {L : List (Set Euclidean3)} (hl : Jets P L a) : Jets P L g := by
    induction L with
    | nil => exact hg'
    | cons S L ih =>
      refine ⟨ih hl.1, fun t ht => ?_⟩
      obtain ⟨b, hb, hb'⟩ := hl.2 t ht
      refine ⟨b, fun q hq => ?_, hb'⟩
      rw [hb q hq]
      exact congrArg Neg.neg (integral_congr_ae (he.mul EventuallyEq.rfl))
  exact aux ha'.1

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace
noncomputable section
namespace Neumann

variable {P Q : FlatRegion} {v t d : Euclidean3} {s : ℝ} {n k : ℕ}
    {u g a b f z : Euclidean3 → ℝ} {w G : Euclidean3 → Euclidean3}
    {A : Euclidean3 → EndThree}

open scoped Convolution
open ContinuousLinearMap

def capBump (n : ℕ) : ContDiffBump (0 : Euclidean3) :=
  ⟨(1 / ((n : ℝ) + 1)) / 2, 1 / (n + 1), by positivity, by
    have : (0 : ℝ) < 1 / (n + 1) := by positivity
    linarith⟩

lemma capBump_limit : Tendsto (fun n => (capBump n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def blur (u : Euclidean3 → ℝ) (n : ℕ) :=
  (capBump n).normed volume ⋆[lsmul ℝ ℝ, volume] u

lemma blur_ae (h : Integrable u) :
    ∀ᵐ x ∂volume, Tendsto (fun n => blur u n x) atTop (𝓝 (u x)) :=
  ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
    capBump_limit (Eventually.of_forall fun n => by simp only [capBump]; linarith)
    h.locallyIntegrable

lemma blur_cont (h : Integrable u) (n : ℕ) : Continuous (blur u n) :=
  (capBump n).hasCompactSupport_normed.continuous_convolution_left _
    (capBump n).continuous_normed h.locallyIntegrable

lemma blur_int (h : Integrable u) (n : ℕ) : Integrable (blur u n) :=
  (capBump n).integrable_normed.integrable_convolution _ h

lemma blur_bound (u : Euclidean3 → ℝ) (n : ℕ) (x : Euclidean3) :
    ‖blur u n x‖ ≤ blur (fun y => ‖u y‖) n x := by
  unfold blur
  rw [convolution_def, convolution_def]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [lsmul_apply, norm_mul, Real.norm_of_nonneg ((capBump n).nonneg_normed _), smul_eq_mul]

lemma blur_limit (h : Integrable u) :
    Tendsto (fun n => ∫ y, ‖blur u n y - u y‖) atTop (𝓝 0) := by
  let B := fun n => blur (fun y => ‖u y‖) n
  let F := fun n y => max (-‖u y‖) (‖blur u n y - u y‖ - B n y)
  have hi (n) : Integrable (F n) :=
    h.norm.neg.sup (((blur_int h n).sub h).norm.sub (blur_int h.norm n))
  have ht : Tendsto (fun n => ∫ y, F n y) atTop (𝓝 (∫ y, -‖u y‖)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖u y‖)
      (fun n => (hi n).1) h.norm (fun n => Eventually.of_forall fun y => ?_) ?_
    · rw [Real.norm_eq_abs, abs_le]
      have hb : ‖blur u n y‖ ≤ B n y := blur_bound u n y
      exact ⟨le_max_left _ _, max_le (neg_le_self (norm_nonneg _))
        (by linarith [norm_sub_le (blur u n y) (u y)])⟩
    · filter_upwards [blur_ae h, blur_ae h.norm] with y hy hy'
      simpa only [sub_self, norm_zero, zero_sub, max_self] using
        (tendsto_const_nhds (x := -‖u y‖)).max
          ((hy.sub (tendsto_const_nhds (x := u y))).norm.sub hy')
  have he (n) : (∫ y, B n y) = ∫ y, ‖u y‖ := by
    unfold B blur
    rw [integral_convolution _ (capBump n).integrable_normed h.norm,
      ContDiffBump.integral_normed, lsmul_apply, one_smul]
  rw [integral_neg] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => (∫ y, F n y) + ∫ y, ‖u y‖) atTop (𝓝 0) by
      simpa using ht.add_const (∫ y, ‖u y‖))
    (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
  rw [← he n, ← integral_add (hi n) (show Integrable (B n) from blur_int h.norm n)]
  exact integral_mono (((blur_int h n).sub h).norm) ((hi n).add (blur_int h.norm n))
    fun y => sub_le_iff_le_add.mp (le_max_right _ _)

lemma SqCap.int (h : SqCap P u) : Integrable (P.cap.indicator u) := by
  have : IsFiniteMeasure (volume.restrict P.cap) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact P.bounded.measure_lt_top⟩
  exact (integrable_indicator_iff P.openCap.measurableSet).mpr (MemLp.integrable (by norm_num) h)

def moll (P : FlatRegion) (u : Euclidean3 → ℝ) := blur (P.cap.indicator u)

lemma moll_eq (P : FlatRegion) (u : Euclidean3 → ℝ) (n : ℕ) (x : Euclidean3) :
    moll P u n x = ∫ y in P.cap, u y * (capBump n).normed volume (x - y) := by
  unfold moll blur
  rw [convolution_eq_swap, ← integral_indicator P.openCap.measurableSet]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by simp [indicator, mul_comm]

lemma moll_diff (h : SqCap P u) (n : ℕ) : Differentiable ℝ (moll P u n) :=
  fun x => ((capBump n).hasCompactSupport_normed.hasFDerivAt_convolution_left _
    (capBump n).contDiff_normed h.int.locallyIntegrable x).differentiableAt

set_option maxHeartbeats 600000 in
lemma CapDeriv.moll (h : CapDeriv P v u g) (hu : SqCap P u)
    (n : ℕ) (x : Euclidean3) (hx : closedBall x (capBump n).rOut ⊆ P.cap) :
    fderiv ℝ (Neumann.moll P u n) x v = Neumann.moll P g n x := by
  let B := capBump n
  let p := B.normed volume
  have hp : ContDiff ℝ 1 p := B.contDiff_normed
  let q : smoothTests := ⟨fun y => p (x - y), B.contDiff_normed.comp (contDiff_const.sub contDiff_id)⟩
  have hs : tsupport q.val ⊆ P.cap := by
    refine (closure_minimal ?_ isClosed_closedBall).trans hx
    intro y hy
    have ht : x - y ∈ Function.support p := hy
    rw [show Function.support p = ball 0 B.rOut from B.support_normed_eq,
      mem_ball, dist_zero_right] at ht
    rw [mem_closedBall, dist_eq_norm_sub']
    exact ht.le
  have eq (y) : (partialTest q v).val y = -(fderiv ℝ p (x-y) v) := by
    have hl := (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
    have hh := (hp.differentiable one_ne_zero (x-y)).hasFDerivAt.comp y hl
    change fderiv ℝ (p ∘ fun z => x - z) y v = _
    rw [hh.fderiv]
    simp
  rw [moll_eq]
  change _ = ∫ y in P.cap, g y * q.val y
  rw [h q hs]
  simp_rw [eq, mul_neg, integral_neg, neg_neg]
  let L := (lsmul ℝ ℝ (E := ℝ)).flip
  have hc : HasCompactSupport p := B.hasCompactSupport_normed
  unfold Neumann.moll blur
  rw [← convolution_flip]
  erw [(hc.hasFDerivAt_convolution_right L hu.int.locallyIntegrable hp x).fderiv,
    convolution_precompR_apply L hu.int.locallyIntegrable (hc.fderiv ℝ)
      (hp.continuous_fderiv one_ne_zero), convolution_def, ← integral_indicator P.openCap.measurableSet]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by simp [L, indicator, mul_comm]

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace
noncomputable section
namespace Neumann

variable {P Q : FlatRegion} {v t d : Euclidean3} {s : ℝ} {n k : ℕ}
    {u g a b f z : Euclidean3 → ℝ} {w G : Euclidean3 → Euclidean3}
    {A : Euclidean3 → EndThree}

abbrev Triple := ℝ × ℝ × ℝ

structure InFrame (P : FlatRegion) where
  X : Triple ≃L[ℝ] Euclidean3
  vol : MeasurePreserving X volume volume
  sq : ∀ p : Triple, ‖X p‖ ^ 2 = p.1 ^ 2 + (p.2.1 ^ 2 + p.2.2 ^ 2)
  dir₁ : P.D (X (1,0,0)) ≤ 0
  dir₂ : P.D (X (0,1,0)) ≤ 0
  dir₃ : P.D (X (0,0,1)) ≤ 0

lemma sign_choice (L : ℝ →L[ℝ] ℝ) : ∃ e : ℝ ≃ₗᵢ[ℝ] ℝ, L (e 1) ≤ 0 := by
  rcases le_total (L 1) 0 with h | h
  · exact ⟨LinearIsometryEquiv.refl ℝ ℝ, h⟩
  · exact ⟨LinearIsometryEquiv.neg ℝ, by change L (-1) ≤ 0; simpa using h⟩

set_option maxHeartbeats 900000 in
lemma inward_frame (P : FlatRegion) : Nonempty (InFrame P) := by
  let B := WithLp 2 (ℝ × ℝ)
  let E := WithLp 2 (ℝ × B)
  have he : Module.finrank ℝ E = Module.finrank ℝ Euclidean3 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × B)).finrank_eq, Module.finrank_prod,
      (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod,
      finrank_euclideanSpace_fin, Module.finrank_self]
  let R := (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ Euclidean3) (finCongr he)
  let J := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
  let H := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ B).symm
  let Y := ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr J).trans
    (H.trans R.toContinuousLinearEquiv)
  have hy : MeasurePreserving Y volume volume :=
    (R.measurePreserving.comp (WithLp.volume_preserving_toLp _ _)).comp
      ((MeasurePreserving.id (μ := (volume : Measure ℝ))).prod (WithLp.volume_preserving_toLp _ _))
  let L := P.D.comp Y.toContinuousLinearMap
  obtain ⟨a, ha⟩ := sign_choice (L.comp (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)))
  obtain ⟨b, hb⟩ := sign_choice (L.comp ((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.inl ℝ ℝ ℝ)))
  obtain ⟨c, hc⟩ := sign_choice (L.comp ((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.inr ℝ ℝ ℝ)))
  let S := a.toContinuousLinearEquiv.prodCongr
    (b.toContinuousLinearEquiv.prodCongr c.toContinuousLinearEquiv)
  refine ⟨⟨S.trans Y, hy.comp (a.measurePreserving.prod
    (b.measurePreserving.prod c.measurePreserving)), ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨x,y,z⟩
    change ‖R (WithLp.toLp 2 (a x, WithLp.toLp 2 (b y, c z)))‖ ^ 2 = x^2 + (y^2 + z^2)
    rw [R.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    change ‖a x‖^2 + ‖WithLp.toLp 2 (b y, c z)‖^2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖a x‖^2 + (‖b y‖^2 + ‖c z‖^2) = _
    simp [Real.norm_eq_abs]
  · change L (a 1, b 0, c 0) ≤ 0
    rw [map_zero, map_zero]
    exact ha
  · change L (a 0, b 1, c 0) ≤ 0
    rw [map_zero, map_zero]
    exact hb
  · change L (a 0, b 0, c 1) ≤ 0
    rw [map_zero, map_zero]
    exact hc

def cube3 (s : ℝ) : Set Triple := Icc 0 s ×ˢ Icc 0 s ×ˢ Icc 0 s

def boxAvg (F : InFrame P) (s : ℝ) (u : Euclidean3 → ℝ) (x : Euclidean3) :=
  ∫ p in cube3 s, u (x + F.X p)

lemma cube_compact (s : ℝ) : IsCompact (cube3 s) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

lemma box_cont (F : InFrame P) (s : ℝ) (hu : Continuous u) : Continuous (boxAvg F s u) :=
  continuous_parametric_integral_of_continuous (f := fun x p => u (x + F.X p)) (hu.comp
    (continuous_fst.add (F.X.continuous.comp continuous_snd))) (cube_compact s)

lemma box_bound (F : InFrame P) (s : ℝ) (hu : Integrable u) (hg : Integrable g)
    (x : Euclidean3) : dist (boxAvg F s u x) (boxAvg F s g x) ≤ ∫ y, ‖u y - g y‖ := by
  have hm := (measurePreserving_add_left (volume : Measure Euclidean3) x).comp F.vol
  have he := (Homeomorph.addLeft x).measurableEmbedding.comp F.X.toHomeomorph.measurableEmbedding
  have hi := (hm.integrable_comp_emb he).mpr hu
  have hj := (hm.integrable_comp_emb he).mpr hg
  unfold boxAvg
  rw [dist_eq_norm_sub, ← hm.integral_comp he (fun y => ‖u y - g y‖)]
  erw [← integral_sub hi.integrableOn hj.integrableOn]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral (hi.sub hj).norm (Eventually.of_forall fun _ => norm_nonneg _))

lemma box_limit (F : InFrame P) (s : ℝ) (hu : Integrable u) :
    ∃ f, Continuous f ∧ ∀ x, Tendsto (fun n => boxAvg F s (blur u n) x) atTop (𝓝 (f x)) := by
  have ht : TendstoUniformly (fun n => boxAvg F s (blur u n)) (boxAvg F s u) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(blur_limit hu).eventually (gt_mem_nhds hε)] with n hn x
    rw [dist_comm]
    exact (box_bound F s (blur_int hu n) hu x).trans_lt hn
  exact ⟨_, ht.continuous (Eventually.of_forall fun n => box_cont F s (blur_cont hu n)).frequently,
    fun x => ht.tendsto_at x⟩

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace
noncomputable section
namespace Neumann

variable {P Q : FlatRegion} {v t d : Euclidean3} {s : ℝ} {n k : ℕ}
    {u g a b f z : Euclidean3 → ℝ} {w G : Euclidean3 → Euclidean3}
    {A : Euclidean3 → EndThree}

inductive CutJet (P : FlatRegion) (s : ℝ) : (Euclidean3 → ℝ) → Prop where
  | mul {u a : Euclidean3 → ℝ} : AllJets P u → ContDiff ℝ ∞ a → tsupport a ⊆ ball 0 (s/2) → CutJet P s (a * u)
  | add {u g : Euclidean3 → ℝ} : CutJet P s u → CutJet P s g → CutJet P s (u + g)

lemma CutJet.sq (h : CutJet P s u) : SqCap P u := by
  induction h with
  | mul hu ha _ => exact hu.sq.mul ha
  | add _ _ ih il => exact MemLp.add ih il

lemma CutJet.off (h : CutJet P s u) {x : Euclidean3} (hx : s/2 ≤ ‖x‖) : u x = 0 := by
  induction h with
  | @mul u a hu ha hs =>
    have ht : x ∉ tsupport a := fun he => hx.not_gt (by simpa using hs he)
    simp [image_eq_zero_of_notMem_tsupport ht]
  | add _ _ ih il => simp [ih, il]

lemma CutJet.next (h : CutJet P s u) (v : Euclidean3) :
    ∃ g, CapDeriv P v u g ∧ CutJet P s g := by
  induction h with
  | mul hu ha hs =>
    obtain ⟨g, hg, h'⟩ := hu.next v
    exact ⟨_, hg.mul hu.sq h'.sq ha, .add (.mul h' ha hs)
      (.mul hu ((ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
        ((tsupport_fderiv_apply_subset ℝ v).trans hs))⟩
  | add h l ih il =>
    obtain ⟨a, ha, ha'⟩ := ih
    obtain ⟨b, hb, hb'⟩ := il
    exact ⟨_, ha.add hb h.sq ha'.sq l.sq hb'.sq, .add ha' hb'⟩

variable (F : InFrame P) {x : Euclidean3}

def InFrame.path (x : Euclidean3) (a b c : ℝ) :=
  x + a • F.X (1,0,0) + b • F.X (0,1,0) + c • F.X (0,0,1)

lemma InFrame.path_eq (a b c : ℝ) :
    F.path x a b c = x + F.X (a,b,c) := by
  unfold path
  rw [add_assoc, add_assoc, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  simp [Prod.smul_mk, Prod.mk_add_mk]

lemma InFrame.inward (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    P.D (F.X (a,b,c)) ≤ 0 := by
  have he := F.path_eq (x := 0) a b c
  rw [zero_add] at he
  rw [← he]
  simp only [InFrame.path, map_add, map_smul, zero_add, smul_eq_mul]
  exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha F.dir₁)
    (mul_nonpos_of_nonneg_of_nonpos hb F.dir₂)) (mul_nonpos_of_nonneg_of_nonpos hc F.dir₃)

def BoxSafe (x : Euclidean3) (s : ℝ) (n : ℕ) :=
  ∀ a ∈ Icc (0 : ℝ) s, ∀ b ∈ Icc (0 : ℝ) s, ∀ c ∈ Icc (0 : ℝ) s,
    ∀ y ∈ closedBall (F.path x a b c) (capBump n).rOut, y ∈ P.cap ∧
      (a = s ∨ b = s ∨ c = s → s/2 ≤ ‖y‖)

lemma InFrame.safe (hs : 0 < s) (hr : 3*s < P.r)
    (hx : x ∈ (P.shrink (show 0 < s/4 by positivity)).cap) :
    ∀ᶠ n in atTop, BoxSafe F x s n := by
  let Q := P.shrink (show 0 < s/4 by positivity)
  obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.mp Q.openCap x hx
  filter_upwards [capBump_limit.eventually (gt_mem_nhds hδ)] with n hn
  intro a ha b hb c hc y hy
  rw [F.path_eq, mem_closedBall, dist_eq_norm_sub] at hy
  let V := F.X (a,b,c)
  have hz : y - V ∈ Q.cap := by
    apply hd
    rw [mem_ball, dist_eq_norm_sub, show y - V - x = y - (x + V) by abel]
    exact hy.trans_lt hn
  have hz' : ‖y - V‖ < s/4 := by simpa [Q, FlatRegion.shrink] using hz.1
  have hV : ‖V‖ ^ 2 = a^2 + (b^2 + c^2) := F.sq _
  have h₁ : ‖V‖ ≤ 2*s := by
    nlinarith [pow_le_pow_left₀ ha.1 ha.2 2, pow_le_pow_left₀ hb.1 hb.2 2,
      pow_le_pow_left₀ hc.1 hc.2 2]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball, dist_zero_right]
    have h := norm_add_le (y-V) V
    rw [sub_add_cancel] at h
    linarith
  · change P.D y < P.b
    have h : P.D (y - V) < P.b := hz.2
    rw [map_sub] at h
    have hv : P.D V ≤ 0 := F.inward a b c ha.1 hb.1 hc.1
    linarith
  · intro h
    have hv : s ≤ ‖V‖ := by
      rcases h with h | h | h <;> rw [h] at hV <;>
        nlinarith [norm_nonneg V, sq_nonneg a, sq_nonneg b, sq_nonneg c]
    linarith [norm_sub_norm_le V y, norm_sub_rev y V]

lemma box_iterated (h : Continuous u) :
    boxAvg F s u x = ∫ a in Icc (0 : ℝ) s, ∫ b in Icc (0 : ℝ) s,
      ∫ c in Icc (0 : ℝ) s, u (F.path x a b c) := by
  simp_rw [F.path_eq]
  have hc : Continuous (fun p : Triple => u (x + F.X p)) := h.comp (continuous_const.add F.X.continuous)
  unfold boxAvg cube3
  erw [setIntegral_prod (μ := volume) (ν := volume) _ (hc.continuousOn.integrableOn_compact (cube_compact s))]
  apply integral_congr_ae
  refine Eventually.of_forall fun a => ?_
  apply setIntegral_prod (μ := volume) (ν := volume)
  exact (hc.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace
noncomputable section
namespace Neumann

variable {P Q : FlatRegion} {v t d : Euclidean3} {s : ℝ} {n k : ℕ}
    {u g a b f z : Euclidean3 → ℝ} {w G : Euclidean3 → Euclidean3}
    {A : Euclidean3 → EndThree}

variable {x : Euclidean3} {F : InFrame P}

lemma line_moll (hu : CutJet P s u) (hg : CutJet P s g) (hd : CapDeriv P v u g)
    (hs : 0 < s)
    (h : ∀ t ∈ Icc (0 : ℝ) s, closedBall (x + t • v) (capBump n).rOut ⊆ P.cap)
    (hz : ∀ y ∈ closedBall (x + s • v) (capBump n).rOut, s/2 ≤ ‖y‖) :
    (∫ t in Icc (0 : ℝ) s, moll P g n (x + t • v)) = -moll P u n x := by
  have he : moll P u n (x + s • v) = 0 := by
    rw [moll_eq]
    apply integral_eq_zero_of_ae
    refine Eventually.of_forall fun y => ?_
    simp only [Pi.zero_apply]
    by_cases hy : y ∈ closedBall (x + s • v) (capBump n).rOut
    · rw [hu.off (hz y hy), zero_mul]
    · have hq : x + s • v - y ∉ tsupport ((capBump n).normed volume) := by
        rw [ContDiffBump.tsupport_normed_eq, mem_closedBall, dist_zero_right, ← dist_eq_norm_sub,
          dist_comm]
        exact hy
      rw [image_eq_zero_of_notMem_tsupport hq, mul_zero]
  let l := fun t : ℝ => x + t • v
  have hl : Continuous l := continuous_const.add (continuous_id.smul continuous_const)
  have hi : Continuous (moll P g n ∘ l) := (blur_cont hg.sq.int n).comp hl
  have H (t) (ht : t ∈ uIcc 0 s) : HasDerivAt (moll P u n ∘ l) ((moll P g n ∘ l) t) t := by
    rw [uIcc_of_le hs.le] at ht
    change HasDerivAt _ (moll P g n (l t)) t
    rw [← hd.moll hu.sq n (l t) (h t ht)]
    apply (moll_diff hu.sq n (l t)).hasFDerivAt.comp_hasDerivAt
    simpa [l] using ((hasDerivAt_id' t).smul_const v).const_add x
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt H (hi.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hs.le, ← integral_Icc_eq_integral_Ioc] at eq
  simpa only [Function.comp_apply, l, he, zero_sub, zero_smul, add_zero] using eq

set_option maxHeartbeats 800000 in
lemma CutJet.box (hu : CutJet P s u) (F : InFrame P) (hs : 0 < s) :
    ∃ g, CutJet P s g ∧ ∀ n x, BoxSafe F x s n →
      boxAvg F s (moll P g n) x = -moll P u n x := by
  obtain ⟨p, hp, hp'⟩ := hu.next (F.X (1,0,0))
  obtain ⟨q, hq, hq'⟩ := hp'.next (F.X (0,1,0))
  obtain ⟨r, hr, hr'⟩ := hq'.next (F.X (0,0,1))
  refine ⟨r, hr', fun n x H => ?_⟩
  have h0 := left_mem_Icc.mpr hs.le
  have h1 := right_mem_Icc.mpr hs.le
  have h₁ : (∫ a in Icc (0 : ℝ) s, moll P p n (x + a • F.X (1,0,0))) =
      -moll P u n x := by
    apply line_moll hu hp' hp hs
    · intro a ha y hy
      exact (H a ha 0 h0 0 h0 y (by simpa [InFrame.path] using hy)).1
    · intro y hy
      exact (H s h1 0 h0 0 h0 y (by simpa [InFrame.path] using hy)).2 (.inl rfl)
  erw [box_iterated F (blur_cont hr'.sq.int n), ← h₁]
  refine setIntegral_congr_fun measurableSet_Icc fun a ha => ?_
  have h₂ := line_moll hp' hq' hq hs (n := n) (x := x + a • F.X (1,0,0))
    (fun b hb y hy => (H a ha b hb 0 h0 y (by simpa [InFrame.path] using hy)).1)
    (fun y hy => (H a ha s h1 0 h0 y (by simpa [InFrame.path] using hy)).2 (.inr (.inl rfl)))
  refine Eq.trans ?_ ((congrArg Neg.neg h₂).trans (neg_neg _))
  rw [← integral_neg]
  exact setIntegral_congr_fun measurableSet_Icc fun b hb =>
    line_moll hq' hr' hr hs (fun c hc y hy => (H a ha b hb c hc y hy).1)
      (fun y hy => (H a ha b hb s h1 y hy).2 (.inr (.inr rfl)))

def core (P : FlatRegion) := P.shrink (show 0 < P.r/4/4 by have := P.pos; positivity)

lemma core_sub (P : FlatRegion) : (core P).cap ⊆ P.cap :=
  P.subset _ (by linarith [P.pos])

theorem AllJets.continuous_rep (hu : AllJets P u) :
    ∃ f, Continuous f ∧ u =ᵐ[volume.restrict (core P).cap] f := by
  let s := P.r / 4
  have hs : 0 < s := by unfold s; linarith [P.pos]
  have hr : 3*s < P.r := by unfold s; linarith [P.pos]
  let η : ContDiffBump (0 : Euclidean3) := ⟨s/4, s/3, by positivity, by linarith⟩
  have h : CutJet P s (⇑η * u) := by
    apply CutJet.mul hu η.contDiff
    rw [η.tsupport_eq]
    exact closedBall_subset_ball (by change s/3 < s/2; linarith)
  obtain ⟨F⟩ := inward_frame P
  obtain ⟨g, hg, he⟩ := h.box F hs
  obtain ⟨p, hp, ht⟩ := box_limit F s hg.sq.int
  refine ⟨-p, hp.neg, ?_⟩
  filter_upwards [ae_restrict_mem (core P).openCap.measurableSet,
    ae_restrict_of_ae (blur_ae h.sq.int)] with x hx hx'
  have he' : P.cap.indicator (⇑η * u) x = u x := by
    rw [indicator_of_mem (core_sub P hx), Pi.mul_apply,
      η.one_of_mem_closedBall (ball_subset_closedBall hx.1), one_mul]
  rw [he'] at hx'
  refine tendsto_nhds_unique hx' ((ht x).neg.congr' ?_)
  filter_upwards [F.safe hs hr hx] with n hn
  change -boxAvg F s (moll P g n) x = moll P _ n x
  rw [he n x hn, neg_neg]

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace
noncomputable section
namespace Neumann

variable {P Q : FlatRegion} {v t d : Euclidean3} {s : ℝ} {n k : ℕ}
    {u g a b f z : Euclidean3 → ℝ} {w G : Euclidean3 → Euclidean3}
    {A : Euclidean3 → EndThree}

variable {x : Euclidean3} {G₁ : Euclidean3 → Euclidean3 → ℝ}

lemma CapDeriv.change_rep (h : CapDeriv P v u g)
    (hu : u =ᵐ[volume.restrict P.cap] a) (hg : g =ᵐ[volume.restrict P.cap] b) :
    CapDeriv P v a b := by
  intro q hq
  refine (integral_congr_ae (hg.symm.mul (EventuallyEq.rfl (f := q.val)))).trans ((h q hq).trans ?_)
  exact congrArg Neg.neg (integral_congr_ae (hu.mul EventuallyEq.rfl))

lemma moll_at (h : Continuous u) (hx : x ∈ P.cap)
    {ι : Type} {l : Filter ι} {N : ι → ℕ} {X : ι → Euclidean3}
    (hn : Tendsto N l atTop) (ht : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => moll P u (N i) (X i)) l (𝓝 (u x)) := by
  have hi : SqCap P u := mem_bounded P.openCap P.bounded h
  have hc : Tendsto (P.cap.indicator u) (𝓝 x) (𝓝 (u x)) := by
    refine (h.tendsto x).congr' ?_
    filter_upwards [P.openCap.mem_nhds hx] with y hy
    rw [indicator_of_mem hy]
  exact ContDiffBump.convolution_tendsto_right (φ := fun i => capBump (N i))
    (g := fun _ => P.cap.indicator u) (capBump_limit.comp hn)
    (Eventually.of_forall fun _ => hi.int.1) (hc.comp tendsto_snd) ht

lemma derivative_at (h : Continuous u) (hg : Continuous g) (hd : CapDeriv P v u g)
    (hx : x ∈ P.cap) :
    Tendsto (fun p : ℕ × Euclidean3 => fderiv ℝ (moll P u p.1) p.2 v)
      (atTop ×ˢ 𝓝 x) (𝓝 (g x)) := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp P.openCap x hx
  have ht := moll_at hg hx (l := atTop ×ˢ 𝓝 x) tendsto_fst tendsto_snd
  refine ht.congr' ?_
  have he : ∀ᶠ n in atTop, (capBump n).rOut < r/2 :=
    capBump_limit.eventually (gt_mem_nhds (by positivity))
  filter_upwards [tendsto_fst.eventually he,
    tendsto_snd.eventually (ball_mem_nhds x (show 0 < r/2 by positivity))] with p hp h'
  have h₁ : (capBump p.1).rOut < r/2 := hp
  have h₂ : dist p.2 x < r/2 := h'
  exact (hd.moll (mem_bounded P.openCap P.bounded h) _ _
    ((closedBall_subset_ball' (by linarith : (capBump p.1).rOut + dist p.2 x < r)).trans hb)).symm

def assemble (G : Euclidean3 → Euclidean3 → ℝ) (x : Euclidean3) :=
  let e := stdOrthonormalBasis ℝ Euclidean3
  ∑ i, G (e i) x • innerSL ℝ (e i)

lemma assemble_cont (h : ∀ v, Continuous (G₁ v)) : Continuous (assemble G₁) :=
  continuous_finsetSum _ fun _ _ => (h _).smul continuous_const

lemma reassemble (L : Euclidean3 →L[ℝ] ℝ) :
    let e := stdOrthonormalBasis ℝ Euclidean3
    (∑ i, L (e i) • innerSL ℝ (e i)) = L := by
  intro e
  ext y
  rw [sum_apply]
  have he := congrArg L (e.sum_repr y)
  simp only [map_sum, map_smul, OrthonormalBasis.repr_apply_apply, smul_eq_mul] at he
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans he

lemma classical_cap (hu : Continuous u) (hg : ∀ v, Continuous (G₁ v))
    (hd : ∀ v, CapDeriv P v u (G₁ v)) (hx : x ∈ P.cap) :
    HasFDerivAt u (assemble G₁ x) x := by
  have hi : SqCap P u := mem_bounded P.openCap P.bounded hu
  refine hasFDerivAt_of_tendstoLocallyUniformlyOn P.openCap
    (f' := fun n => fderiv ℝ (moll P u n)) ?_
    (fun n y _ => (moll_diff hi n y).hasFDerivAt)
    (fun y hy => moll_at hu hy tendsto_id tendsto_const_nhds) hx
  rw [P.openCap.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro y hy
  let e := stdOrthonormalBasis ℝ Euclidean3
  have ht : Tendsto (fun p : ℕ × Euclidean3 => fderiv ℝ (moll P u p.1) p.2)
      (atTop ×ˢ 𝓝 y) (𝓝 (assemble G₁ y)) := by
    have he := tendsto_finsetSum Finset.univ (fun i _ =>
      (derivative_at hu (hg (e i)) (hd (e i)) hy).smul_const (innerSL ℝ (e i)))
    exact he.congr fun p => reassemble _
  exact ((((assemble_cont hg).tendsto y).comp tendsto_snd).prodMk_nhds ht).mono_right
    (nhds_le_uniformity _)

lemma classical_closed (hu : Continuous u) (hg : ∀ v, Continuous (G₁ v))
    (hd : ∀ v, CapDeriv P v u (G₁ v)) (x : Euclidean3) :
    HasFDerivWithinAt u (assemble G₁ x) (closure P.cap) x := by
  have hd' : ∀ y ∈ P.cap, HasFDerivAt u (assemble G₁ y) y :=
    fun _ hy => classical_cap hu hg hd hy
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hd' y hy).differentiableAt.differentiableWithinAt)
    ((convex_ball (0 : Euclidean3) P.r).inter (convex_halfSpace_lt P.D.isLinear P.b))
    P.openCap (fun _ _ => hu.continuousWithinAt) ?_
  exact ((assemble_cont hg).continuousWithinAt (s := P.cap) (x := x)).congr'
    (eventually_mem_nhdsWithin.mono fun y hy => (hd' y hy).fderiv.symm)

end Neumann
end

open Set Filter Topology OMA.S_mo_412149 MeasureTheory Metric
open scoped ContDiff InnerProductSpace
noncomputable section
namespace Neumann

variable {P Q : FlatRegion} {v t d : Euclidean3} {s : ℝ} {n k : ℕ}
    {u g a b f z : Euclidean3 → ℝ} {w G : Euclidean3 → Euclidean3}
    {A : Euclidean3 → EndThree}

lemma FlatRegion.closed_face (P : FlatRegion) (hd : Function.Surjective P.D) (hb : P.b = 0) :
    ball (0 : Euclidean3) P.r ∩ P.D ⁻¹' Iic 0 ⊆ closure P.cap := by
  unfold FlatRegion.cap FlatRegion.side
  rw [hb]
  refine Subset.trans ?_ isOpen_ball.inter_closure
  rw [P.D.closure_preimage hd, closure_Iio]

lemma FlatRegion.unique_closure (P : FlatRegion) : UniqueDiffOn ℝ (closure P.cap) := by
  have hc : Convex ℝ P.cap :=
    (convex_ball (0 : Euclidean3) P.r).inter (convex_halfSpace_lt P.D.isLinear P.b)
  have h0 : (0 : Euclidean3) ∈ closure P.cap := by
    rcases P.shape with ⟨_, hb⟩ | ⟨hd, hb⟩
    · exact subset_closure ⟨mem_ball_self P.pos, show P.D 0 < P.b by simp [hb]⟩
    · exact P.closed_face hd hb ⟨mem_ball_self P.pos, show P.D 0 ≤ 0 by simp⟩
  apply uniqueDiffOn_convex hc.closure
  exact (nonempty_of_mem h0).of_closure.mono (interior_maximal subset_closure P.openCap)

lemma AllJets.rep_order (hu : AllJets P u) (hf : Continuous f)
    (he : u =ᵐ[volume.restrict (core P).cap] f) (n : ℕ) :
    ContDiffOn ℝ n f (closure (core P).cap) := by
  induction n generalizing u f with
  | zero => simpa only [Nat.cast_zero, contDiffOn_zero] using hf.continuousOn
  | succ n ih =>
    let Q := core P
    choose g hd hg using hu.next
    choose G hG heG using fun v => (hg v).continuous_rep
    have h (v) : CapDeriv Q v f (G v) :=
      ((hd v).smaller (core_sub P)).change_rep he (heG v)
    have h' := classical_closed hf hG h
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_apply Q.unique_closure]
    refine ⟨fun y _ => (h' y).differentiableWithinAt, by simp, fun t => ?_⟩
    let e := stdOrthonormalBasis ℝ Euclidean3
    have hc (v) : ContDiffOn ℝ n (G v) (closure Q.cap) := ih (hg v) (hG v) (heG v)
    have H : ContDiffOn ℝ n (fun x => ∑ i, G (e i) x * ⟪e i, t⟫_ℝ) (closure Q.cap) :=
      ContDiffOn.sum fun i _ => (hc (e i)).mul contDiffOn_const
    apply H.congr
    intro y hy
    rw [(h' y).fderivWithin (Q.unique_closure y hy)]
    simp only [assemble, sum_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, e]

theorem AllJets.rep_smooth (hu : AllJets P u) :
    ∃ f, ContDiffOn ℝ ∞ f (closure (core P).cap) ∧ u =ᵐ[volume.restrict (core P).cap] f := by
  obtain ⟨f, hf, he⟩ := hu.continuous_rep
  exact ⟨f, contDiffOn_infty.mpr (hu.rep_order hf he), he⟩

lemma FlatRegion.local_rep (P : FlatRegion)
    (hf : ContDiffOn ℝ ∞ f (closure P.cap)) (he : u =ᵐ[volume.restrict P.cap] f) :
    LocalSmooth P.cap 0 u := by
  rcases P.shape with ⟨_, hb⟩ | ⟨hd, hb⟩
  · refine ⟨P.cap, f, P.openCap, ⟨mem_ball_self P.pos, show P.D 0 < P.b by simp [hb]⟩,
      hf.mono subset_closure, ?_⟩
    rwa [inter_self]
  · obtain ⟨W, F, ho, hw, hF, hag⟩ := seeley P.D hd P.r P.pos f (hf.mono (P.closed_face hd hb))
    refine ⟨W, F, ho, hw, hF, ?_⟩
    filter_upwards [ae_restrict_mem (P.openCap.inter ho).measurableSet,
      ae_restrict_of_ae_restrict_of_subset inter_subset_left he] with y hy hy'
    have hyD : P.D y < P.b := hy.1.2
    exact hy'.trans (hag ⟨⟨hy.1.1, hyD.le.trans_eq hb⟩, hy.2⟩)

lemma local_larger (hs : 0 < s) (h : LocalSmooth (P.shrink hs).cap 0 u) :
    LocalSmooth P.cap 0 u := by
  obtain ⟨W, F, ho, hw, hf, he⟩ := h
  refine ⟨W ∩ ball 0 s, F, ho.inter isOpen_ball, ⟨hw, mem_ball_self hs⟩,
    hf.mono inter_subset_left, ?_⟩
  have hsub : P.cap ∩ (W ∩ ball 0 s) ⊆ (P.shrink hs).cap ∩ W :=
    fun _ hy => ⟨⟨hy.2.2, hy.1.2⟩, hy.2.1⟩
  exact ae_restrict_of_ae_restrict_of_subset hsub he

theorem flat_regularity : FlatRegularity := by
  intro P A f z w h
  have hs := half_pos P.pos
  obtain ⟨u, hu, he⟩ := (h.all_mixed hs (half_lt_self P.pos)).rep_smooth
  exact local_larger hs (local_larger _ ((core (P.shrink hs)).local_rep hu he))

end Neumann
end

theorem OMA.solution : type_of% @OMA.S_mo_412149.main :=
  Neumann.reduction_flat Neumann.flat_regularity
