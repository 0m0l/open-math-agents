import OMAStatements.S_mo_223126

open Set Filter MeasureTheory Topology
namespace OMA.S_mo_223126

abbrev Vert (d : ℕ) := Fin (d + 1) → Ambient d
abbrev Hull {d : ℕ} (p : Vert d) := convexHull ℝ (range p)
abbrev Arr (d m : ℕ) := Fin m → Vert d
abbrev Cover {d m : ℕ} (p : Arr d m) := ⋃ i, Hull (p i)
abbrev Inside {d m : ℕ} (p : Arr d m) := ⋃ i, interior (Hull (p i))
abbrev Fits {d m : ℕ} (K : ConvexBody (Ambient d)) : Set (Arr d m) := {p | ∀ i j, p i j ∈ K.carrier}
noncomputable def deficit {d m : ℕ} (K : ConvexBody (Ambient d)) (p : Arr d m) : ENNReal := volume (K.carrier \ Cover p)
abbrev Sx (d : ℕ) := Affine.Simplex ℝ (Ambient d) d
abbrev vertices {d m : ℕ} (D : Fin m → Sx d) : Arr d m := fun i => (D i).points
variable {d m : ℕ}

lemma hullClosed (p : Vert d) : IsClosed (Hull p) :=
  (finite_range p).isClosed_convexHull ℝ

lemma independent_of_interior {p : Vert d} (h : (interior (Hull p)).Nonempty) :
    AffineIndependent ℝ p := by
  apply (affineIndependent_iff_le_finrank_vectorSpan ℝ p (n := d) (by simp)).2
  have hs := affineSpan_eq_top_of_nonempty_interior h
  rw [← direction_affineSpan, hs, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]

lemma interior_of_independent {p : Vert d} (h : AffineIndependent ℝ p) :
    (interior (Hull p)).Nonempty := by
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  apply h.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
  simp

lemma hullHalfspace {p : Vert d} (f : Ambient d →L[ℝ] ℝ) {u : ℝ}
    (h : ∀ j, f (p j) ≤ u) {z : Ambient d} (hz : z ∈ Hull p) : f z ≤ u :=
  convexHull_min (by rintro _ ⟨j, rfl⟩; exact h j)
    (convex_halfSpace_le f.toLinearMap.isLinear u) hz

lemma hullSeparate {p : Vert d} {x : Ambient d} (h : x ∉ Hull p) :
    ∃ (f : Ambient d →L[ℝ] ℝ) (u : ℝ), (∀ j, f (p j) < u) ∧ u < f x := by
  obtain ⟨f, u, hf, hv⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (range p)) (hullClosed p) h
  exact ⟨f, u, fun j => hf _ (subset_convexHull ℝ _ (mem_range_self j)), hv⟩

lemma hullPerturb {p q : Vert d} {x : Ambient d} {r : ℝ} (hr : 0 < r)
    (hb : Metric.ball x (2 * r) ⊆ Hull p) (hp : ∀ j, dist (p j) (q j) < r) :
    x ∈ Hull q := by
  by_contra hx
  obtain ⟨f, u, hf, hv⟩ := hullSeparate hx
  let e := InnerProductSpace.toDual ℝ (Ambient d)
  let a := e.symm f
  have he : e a = f := e.apply_symm_apply f
  have hn : ‖a‖ = ‖f‖ := (e.norm_map a).symm.trans (congrArg norm he)
  have hfne : f ≠ 0 := by
    intro h
    have h0 := hf 0
    simp [h] at h0 hv
    linarith
  have ha : 0 < ‖a‖ := by rw [hn]; exact norm_pos_iff.mpr hfne
  let w := (r / ‖a‖) • a
  have hw : ‖w‖ = r := by
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr ha), div_mul_cancel₀ _ ha.ne']
  have hfw : f w = r * ‖f‖ := by
    rw [← hn, ← he, InnerProductSpace.toDual_apply_apply]
    dsimp [w]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hz : x + w ∈ Hull p := hb (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hw]
    linarith)
  have ht : f (x + w) ≤ u + ‖f‖ * r := hullHalfspace f (fun j => by
    have hbound := (le_abs_self (f (p j - q j))).trans (f.le_opNorm (p j - q j))
    rw [map_sub, ← dist_eq_norm] at hbound
    have hh := mul_le_mul_of_nonneg_left (hp j).le (norm_nonneg f)
    linarith [hf j]) hz
  rw [map_add, hfw, mul_comm r] at ht
  linarith

set_option maxHeartbeats 800000 in
lemma openHullInterior : IsOpen {z : Vert d × Ambient d | z.2 ∈ interior (Hull z.1)} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨p,x⟩ hx
  have hxi : x ∈ interior (Hull p) := hx
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxi)
  let r := R / 4
  have hr : 0 < r := by dsimp [r]; positivity
  let U := ⋂ j : Fin (d + 1), {q : Vert d | dist (p j) (q j) < r}
  have hU : IsOpen U := isOpen_iInter_of_finite (fun j => isOpen_lt (continuous_const.dist (continuous_apply j)) continuous_const)
  have hp : p ∈ U := mem_iInter.mpr fun j => by simpa using hr
  apply Filter.mem_of_superset ((hU.prod Metric.isOpen_ball).mem_nhds (show (p,x) ∈ U ×ˢ Metric.ball x r from ⟨hp, Metric.mem_ball_self hr⟩))
  rintro ⟨q,y⟩ ⟨hq,hy⟩
  change y ∈ interior (Hull q)
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (Metric.ball_mem_nhds y hr)
  intro z hz
  have hqq : q ∈ U := hq
  apply hullPerturb (p := p) hr _ (fun j => mem_iInter.mp hqq j)
  intro w hw
  apply hball
  have hh : dist y x < r := hy
  simp only [Metric.mem_ball] at hw hz ⊢
  have h1 := dist_triangle w z x
  have h2 := dist_triangle z y x
  dsimp [r] at *
  linarith

lemma openHullExterior : IsOpen {z : Vert d × Ambient d | z.2 ∉ Hull z.1} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨p,x⟩ hx
  obtain ⟨f, u, hf, hv⟩ := hullSeparate hx
  let U := ⋂ j : Fin (d + 1), {q : Vert d | f (q j) < u}
  have hU : IsOpen U := isOpen_iInter_of_finite (fun j =>
    isOpen_lt (f.continuous.comp (continuous_apply j)) continuous_const)
  have hp : p ∈ U := mem_iInter.mpr hf
  let V := {y : Ambient d | u < f y}
  have hV : IsOpen V := isOpen_lt continuous_const f.continuous
  apply Filter.mem_of_superset ((hU.prod hV).mem_nhds (show (p,x) ∈ U ×ˢ V from ⟨hp, hv⟩))
  rintro ⟨q,y⟩ ⟨hq,hy⟩ hyq
  exact (not_lt_of_ge (hullHalfspace f (fun j => (show f (q j) < u from mem_iInter.mp hq j).le) hyq)) hy

lemma fits_iff (K : ConvexBody (Ambient d)) (D : Fin m → Sx d) :
    vertices D ∈ Fits K ↔ Inscribed K.carrier D := by
  constructor
  · intro h i
    exact convexHull_min (by rintro _ ⟨j, rfl⟩; exact h i j) K.convex'
  · intro h i j
    exact h i (subset_convexHull ℝ _ (mem_range_self j))

lemma isOpenCoverExterior : IsOpen {z : Arr d m × Ambient d | z.2 ∉ Cover z.1} := by
  have he : {z : Arr d m × Ambient d | z.2 ∉ Cover z.1} =
      ⋂ i : Fin m, {z : Arr d m × Ambient d | z.2 ∉ Hull (z.1 i)} := by
    ext z; simp
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  have hc : Continuous (fun z : Arr d m × Ambient d => (z.1 i, z.2)) :=
    ((continuous_apply i).comp continuous_fst).prodMk continuous_snd
  exact openHullExterior.preimage hc

lemma isOpenInside : IsOpen {z : Arr d m × Ambient d | z.2 ∈ Inside z.1} := by
  have he : {z : Arr d m × Ambient d | z.2 ∈ Inside z.1} =
      ⋃ i : Fin m, {z : Arr d m × Ambient d | z.2 ∈ interior (Hull (z.1 i))} := by
    ext z; simp
  rw [he]
  apply isOpen_iUnion
  intro i
  have hc : Continuous (fun z : Arr d m × Ambient d => (z.1 i, z.2)) :=
    ((continuous_apply i).comp continuous_fst).prodMk continuous_snd
  exact openHullInterior.preimage hc

lemma compactTube {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {C : Set Y} (hC : IsCompact C) {W : Set (X × Y)} (hW : IsOpen W) {p : X}
    (hp : ∀ y ∈ C, (p,y) ∈ W) : ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, ∀ y ∈ C, (q,y) ∈ W := by
  obtain ⟨U,V,hU,_,hpU,hCV,hUV⟩ := generalized_tube_lemma (isCompact_singleton (x := p)) hC hW (by
    rintro ⟨q,y⟩ ⟨hq,hy⟩
    have hqp : q = p := hq
    subst q
    exact hp y hy)
  exact ⟨U,hU,hpU (mem_singleton p),fun q hq y hy => hUV ⟨hq,hCV hy⟩⟩

lemma lowerDeficit (K : ConvexBody (Ambient d)) : LowerSemicontinuous (deficit (m := m) K) := by
  rw [lowerSemicontinuous_iff]
  intro p
  rw [lowerSemicontinuousAt_iff]
  intro t ht
  have hm : MeasurableSet (K.carrier \ Cover p) := K.isCompact'.isClosed.measurableSet.diff
    (MeasurableSet.iUnion fun i => (hullClosed (p i)).measurableSet)
  obtain ⟨C,hC,hc,hv⟩ := hm.exists_lt_isCompact ht
  obtain ⟨U,hU,hp,hu⟩ := compactTube hc isOpenCoverExterior (p := p) (fun y hy => (hC hy).2)
  filter_upwards [hU.mem_nhds hp] with q hq
  exact hv.trans_le (measure_mono fun y hy => ⟨(hC hy).1, hu q hq y hy⟩)

lemma aeInterior {s : Set (Ambient d)} (hs : IsClosed s) (hc : Convex ℝ s) :
    ∀ᵐ x ∂volume, x ∈ s ↔ x ∈ interior s := by
  have h : volume (frontier s) = 0 := hc.addHaar_frontier volume
  rw [frontier, hs.closure_eq] at h
  have he : {x : Ambient d | ¬ x ∉ s \ interior s} = s \ interior s := by ext x; simp
  have hh : ∀ᵐ x ∂volume, x ∉ s \ interior s := ae_iff.mpr (he.symm ▸ h)
  filter_upwards [hh] with x hx
  exact ⟨fun hxs => by by_contra hxi; exact hx ⟨hxs,hxi⟩, fun hxi => interior_subset hxi⟩

lemma aeCover (p : Arr d m) : ∀ᵐ x ∂volume, x ∈ Cover p ↔ x ∈ Inside p := by
  have hh : ∀ᵐ x ∂volume, ∀ i : Fin m, x ∈ Hull (p i) ↔ x ∈ interior (Hull (p i)) :=
    ae_all_iff.mpr fun i => aeInterior (hullClosed _) (convex_convexHull ℝ _)
  filter_upwards [hh] with x hx
  simp only [Cover, Inside, mem_iUnion]
  exact exists_congr hx

lemma bodyVolumeFinite (K : ConvexBody (Ambient d)) : volume K.carrier < ⊤ :=
  K.isCompact'.measure_lt_top

lemma bodyDiffSmall (K : ConvexBody (Ambient d)) {t : ENNReal} (ht : 0 < t) :
    ∃ C ⊆ interior K.carrier, IsCompact C ∧ volume (K.carrier \ C) < t := by
  have hfin : volume (interior K.carrier) ≠ ⊤ := ((measure_mono interior_subset).trans_lt (bodyVolumeFinite K)).ne
  obtain ⟨C, hC, hc, hv⟩ := isOpen_interior.measurableSet.exists_isCompact_sdiff_lt hfin ht.ne'
  have he : volume (K.carrier \ C) = volume (interior K.carrier \ C) := by
    apply measure_congr
    filter_upwards [aeInterior K.isCompact'.isClosed K.convex'] with x hx
    exact propext (and_congr_left' hx)
  exact ⟨C,hC,hc,he ▸ hv⟩

lemma volNear (K : ConvexBody (Ambient d)) {p : Arr d m} (hp : p ∈ Fits K)
    {t : ENNReal} (ht : deficit K p < t) :
    ∃ C ⊆ Inside p, IsCompact C ∧ volume (K.carrier \ C) < t := by
  have hf : Inside p ⊆ K.carrier := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact convexHull_min (by rintro _ ⟨j, rfl⟩; exact hp i j) K.convex' (interior_subset hi)
  have hdf : volume (K.carrier \ Inside p) = deficit K p := by
    apply measure_congr
    filter_upwards [aeCover p] with x hx
    exact propext (and_congr_right' (not_congr hx.symm))
  obtain ⟨b,hb,hbt⟩ := exists_between ht
  let η := b - deficit K p
  have hη : 0 < η := tsub_pos_of_lt hb
  have hηt : deficit K p + η < t := by
    change deficit K p + (b - deficit K p) < t
    rwa [add_comm, tsub_add_cancel_of_le hb.le]
  have ho : IsOpen (Inside p) := isOpen_iUnion fun _ => isOpen_interior
  obtain ⟨C,hC,hc,hv⟩ := ho.measurableSet.exists_isCompact_sdiff_lt
    ((measure_mono hf).trans_lt (bodyVolumeFinite K)).ne hη.ne'
  refine ⟨C,hC,hc, ?_⟩
  calc
    volume (K.carrier \ C) ≤ volume ((K.carrier \ Inside p) ∪ (Inside p \ C)) := measure_mono (by
      intro x hx
      by_cases h : x ∈ Inside p
      · exact Or.inr ⟨h,hx.2⟩
      · exact Or.inl ⟨hx.1,h⟩)
    _ ≤ volume (K.carrier \ Inside p) + volume (Inside p \ C) := measure_union_le _ _
    _ < t := by rw [hdf]; exact (add_le_add (le_refl (deficit K p)) hv.le).trans_lt hηt

noncomputable def roundGrid (x : ℝ) (n : ℕ) : ℝ := ((⌊x * (2 : ℝ)^n⌋ : ℤ) : ℝ) / (2 : ℝ)^n

lemma tendstoRoundGrid (x : ℝ) : Tendsto (roundGrid x) atTop (𝓝 x) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have ht : Tendsto (fun n : ℕ => ((2 : ℝ)^n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  refine ⟨N, fun n hn => ?_⟩
  have h2 : 0 < (2 : ℝ)^n := by positivity
  have hu : roundGrid x n ≤ x := (div_le_iff₀ h2).mpr (Int.floor_le _)
  have hl : x - ((2 : ℝ)^n)⁻¹ < roundGrid x n := by
    apply (lt_div_iff₀ h2).mpr
    rw [sub_mul, inv_mul_cancel₀ h2.ne']
    linarith [Int.lt_floor_add_one (x * (2 : ℝ)^n)]
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu)]
  linarith [hN n hn]

noncomputable def roundArr {d m : ℕ} (p : Arr d m) (n : ℕ) : Arr d m :=
  fun i j => WithLp.toLp 2 (fun k => roundGrid (p i j k) n)

lemma tendstoRoundArr (p : Arr d m) : Tendsto (roundArr p) atTop (𝓝 p) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr (fun k => tendstoRoundGrid (p i j k)))

lemma arrInteriorNear (K : ConvexBody (Ambient d)) {c : Ambient d}
    (hc : c ∈ interior K.carrier) {p : Arr d m} (hp : p ∈ Fits K)
    {U : Set (Arr d m)} (hU : IsOpen U) (hpu : p ∈ U) :
    ∃ q ∈ U, ∀ i j, q i j ∈ interior K.carrier := by
  let f : ℝ → Arr d m := fun t i j => p i j + t • (c - p i j)
  have hcont : Continuous f := continuous_pi (fun i => continuous_pi (fun j => by
    dsimp [f]; fun_prop))
  have h0 : f 0 = p := by funext i j; simp [f]
  have hopen := hU.preimage hcont
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds (show f 0 ∈ U from h0 ▸ hpu))
  let t := min (r / 2) 1
  have ht : 0 < t := lt_min (by linarith) zero_lt_one
  refine ⟨f t, hrU ?_, fun i j => K.convex'.add_smul_sub_mem_interior (hp i j) hc ⟨ht, min_le_right ..⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
  exact (min_le_left _ _).trans_lt (by linarith)

lemma gridNear (K : ConvexBody (Ambient d)) (hK : (interior K.carrier).Nonempty)
    {p : Arr d m} (hp : p ∈ Fits K)
    {U : Set (Arr d m)} (hU : IsOpen U) (hpu : p ∈ U) :
    ∃ (n : ℕ) (q : Arr d m), q ∈ U ∧ q ∈ Fits K ∧
      ∀ i j k, ∃ a : ℤ, q i j k = (a : ℝ) / (2 : ℝ)^n := by
  obtain ⟨c,hc⟩ := hK
  obtain ⟨q,hq,hqK⟩ := arrInteriorNear K hc hp hU hpu
  let V := ⋂ (i : Fin m) (j : Fin (d+1)), (fun q : Arr d m => q i j) ⁻¹' interior K.carrier
  have hV : IsOpen V := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_interior.preimage ((continuous_apply j).comp (continuous_apply i))
  have hmq : q ∈ U ∩ V := ⟨hq, mem_iInter.mpr fun i => mem_iInter.mpr (hqK i)⟩
  obtain ⟨n, hn⟩ := ((tendstoRoundArr q).eventually ((hU.inter hV).mem_nhds hmq)).exists
  refine ⟨n, roundArr q n, hn.1, ?_, fun i j k => ⟨⌊q i j k * (2 : ℝ)^n⌋, rfl⟩⟩
  intro i j
  exact interior_subset (mem_iInter.mp (mem_iInter.mp hn.2 i) j)

lemma localSimplex {U : Set (Ambient d)} (hU : IsOpen U) {x : Ambient d} (hx : x ∈ U) :
    ∃ D : Sx d, (∀ j, D.points j ∈ U) ∧ x ∈ interior (Hull D.points) := by
  classical
  obtain ⟨s, _, hi, hs⟩ := (isOpen_univ : IsOpen (univ : Set (Ambient d))).exists_subset_affineIndependent_span_eq_top univ_nonempty
  let b₀ : AffineBasis s ℝ (Ambient d) := ⟨Subtype.val, hi, by simpa using hs⟩
  let : Finite s := b₀.finite
  let := Fintype.ofFinite s
  have hcard : Fintype.card s = d + 1 := b₀.card_eq_finrank_add_one.trans (by rw [finrank_euclideanSpace_fin])
  let b := b₀.reindex (Fintype.equivFinOfCardEq hcard)
  let c := Finset.univ.centroid ℝ b
  have hc : c ∈ interior (Hull b) := b.centroid_mem_interior_convexHull
  let W := ⋂ j : Fin (d + 1), (fun t : ℝ => t • (b j - c) + x) ⁻¹' U
  have hW : IsOpen W := isOpen_iInter_of_finite fun j => hU.preimage (by fun_prop)
  have h0 : (0 : ℝ) ∈ W := mem_iInter.mpr fun j => by simpa using hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds h0)
  have ht : 0 < r / 2 := by linarith
  have htr : r / 2 ∈ W := hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]; linarith)
  let e := ((AffineEquiv.homothetyUnitsMulHom c) (Units.mk0 (r / 2) ht.ne')).trans
    (AffineEquiv.constVAdd ℝ (Ambient d) (x - c))
  have he (y : Ambient d) : e y = (r / 2) • (y - c) + x := by
    change (x - c) + (AffineEquiv.homothetyUnitsMulHom c (Units.mk0 (r / 2) ht.ne')) y = _
    rw [show (AffineEquiv.homothetyUnitsMulHom c (Units.mk0 (r / 2) ht.ne')) y = AffineMap.homothety c (r / 2) y by simp]
    change (x - c) + ((r / 2) • (y - c) + c) = _
    abel
  have ec : e c = x := by simp [he]
  let p : Vert d := e ∘ b
  have hp : Hull p = e '' Hull b := by
    change convexHull ℝ (range p) = e.toAffineMap '' convexHull ℝ (range b)
    rw [e.toAffineMap.image_convexHull, ← range_comp]
    rfl
  have hxi : x ∈ interior (Hull p) := by
    let E := (AffineEquiv.toContinuousAffineEquiv e).toHomeomorph
    rw [hp, ← ec]
    change E c ∈ interior (E '' Hull b)
    rw [← E.image_interior]
    exact mem_image_of_mem E hc
  refine ⟨⟨p, independent_of_interior ⟨x,hxi⟩⟩, fun j => ?_, hxi⟩
  change e (b j) ∈ U
  rw [he]
  exact mem_iInter.mp htr j

lemma existenceOfCover (K : ConvexBody (Ambient d)) {t : ENNReal} (ht : 0 < t) :
    ∃ m : ℕ, ∃ D : Fin m → Sx d, Inscribed K.carrier D ∧ uncoveredVolume K.carrier D ≤ t := by
  classical
  obtain ⟨C,hC,hc,hv⟩ := bodyDiffSmall K ht
  let I := {D : Sx d // Hull D.points ⊆ K.carrier}
  let V : I → Set (Ambient d) := fun D => interior (Hull D.val.points)
  have hs : C ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨D,hD,hxD⟩ := localSimplex isOpen_interior (hC hx)
    have hins : Hull D.points ⊆ K.carrier := convexHull_min
      (by rintro _ ⟨j,rfl⟩; exact interior_subset (hD j)) K.convex'
    exact mem_iUnion.mpr ⟨⟨D,hins⟩,hxD⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover V (fun _ => isOpen_interior) hs
  let e := (Fintype.equivFin s).symm
  let D : Fin (Fintype.card s) → Sx d := fun i => (e i).val.val
  refine ⟨_,D,fun i => (e i).val.property,?_⟩
  apply le_trans (measure_mono ?_) hv.le
  intro x hx
  refine ⟨hx.1, fun hxC => ?_⟩
  obtain ⟨b,hb⟩ := mem_iUnion.mp (hs hxC)
  obtain ⟨hb',hxV⟩ := mem_iUnion.mp hb
  exact hx.2 (mem_iUnion.mpr ⟨e.symm ⟨b,hb'⟩, by simpa [D] using (interior_subset hxV : x ∈ Hull b.val.points)⟩)

lemma gridUpper (K : ConvexBody (Ambient d)) (hK : (interior K.carrier).Nonempty)
    (D : Fin m → Sx d) (hD : Inscribed K.carrier D) :
    (⨅ n : ℕ, gridDeficit K.carrier m n) ≤ uncoveredVolume K.carrier D := by
  classical
  let p := vertices D
  have hp : p ∈ Fits K := (fits_iff K D).mpr hD
  apply le_of_forall_gt_imp_ge_of_dense
  intro t ht
  obtain ⟨C,hC,hc,hv⟩ := volNear K hp (show deficit K p < t from ht)
  obtain ⟨U,hU,hpU,hUC⟩ := compactTube hc isOpenInside (p := p) (fun y hy => hC hy)
  choose x hx using fun i : Fin m => interior_of_independent (D i).independent
  let W := ⋂ i : Fin m, {q : Arr d m | x i ∈ interior (Hull (q i))}
  have hW : IsOpen W := by
    apply isOpen_iInter_of_finite
    intro i
    have hc' : Continuous (fun q : Arr d m => (q i, x i)) := (continuous_apply i).prodMk continuous_const
    exact openHullInterior.preimage hc'
  have hpW : p ∈ W := mem_iInter.mpr hx
  obtain ⟨n,q,hq,hqK,hqG⟩ := gridNear K hK hp (hU.inter hW) ⟨hpU,hpW⟩
  let E : Fin m → Sx d := fun i => ⟨q i, independent_of_interior ⟨x i, mem_iInter.mp hq.2 i⟩⟩
  have hcq : C ⊆ Cover q := by
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hUC q hq.1 y hy)
    exact mem_iUnion.mpr ⟨i, interior_subset hi⟩
  have hEt : uncoveredVolume K.carrier E ≤ t :=
    (measure_mono (sdiff_subset_sdiff_right hcq)).trans hv.le
  have hg : gridDeficit K.carrier m n ≤ uncoveredVolume K.carrier E := by
    unfold gridDeficit
    apply sInf_le
    exact ⟨E,(fits_iff K E).mp hqK,hqG,rfl⟩
  exact (iInf_le _ n).trans (hg.trans hEt)

lemma gridLower (K : ConvexBody (Ambient d)) {p : Arr d m}
    (hp : IsMinOn (deficit K) (Fits K) p) :
    deficit K p ≤ (⨅ n : ℕ, gridDeficit K.carrier m n) := by
  apply le_iInf
  intro n
  apply le_sInf
  rintro v ⟨D,hD,_,rfl⟩
  exact hp ((fits_iff K D).mpr hD)

lemma minRealized (K : ConvexBody (Ambient d)) (hK : (interior K.carrier).Nonempty) :
    ∃ D : Fin m → Sx d, Inscribed K.carrier D ∧
      uncoveredVolume K.carrier D ≤ (⨅ n : ℕ, gridDeficit K.carrier m n) := by
  classical
  obtain ⟨x,hx⟩ := hK
  obtain ⟨T,hT,_⟩ := localSimplex isOpen_interior hx
  have hne : (Fits (m := m) K).Nonempty := ⟨fun _ _ => x, fun _ _ => interior_subset hx⟩
  have hc : IsCompact (Fits (m := m) K) :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => K.isCompact'
  have hsemi : LowerSemicontinuousOn (deficit (m := m) K) (Fits K) :=
    (lowerDeficit (m := m) K).lowerSemicontinuousOn (Fits K)
  obtain ⟨p,hp,hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne hc hsemi
  let D : Fin m → Sx d := fun i => if h : AffineIndependent ℝ (p i) then ⟨p i,h⟩ else T
  have hD : Inscribed K.carrier D := (fits_iff K D).mp (by
    intro i j
    by_cases hi : AffineIndependent ℝ (p i)
    · simpa [vertices,D,hi] using hp i j
    · simpa [vertices,D,hi] using (interior_subset (hT j) : T.points j ∈ K.carrier))
  refine ⟨D,hD,?_⟩
  apply le_trans _ (gridLower K hmin)
  apply measure_mono_ae
  filter_upwards [aeCover p] with y hy hyD
  refine ⟨hyD.1, fun h => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hy.mp h)
  have hind := independent_of_interior ⟨y,hi⟩
  exact hyD.2 (mem_iUnion.mpr ⟨i, by simpa [D,hind] using (interior_subset hi : y ∈ Hull (p i))⟩)

lemma feasibleMono (K : ConvexBody (Ambient d)) (hK : (interior K.carrier).Nonempty)
    {m n : ℕ} (hmn : m ≤ n) {t : ENNReal} (D : Fin m → Sx d)
    (hD : Inscribed K.carrier D) (hDt : uncoveredVolume K.carrier D ≤ t) :
    ∃ E : Fin n → Sx d, Inscribed K.carrier E ∧ uncoveredVolume K.carrier E ≤ t := by
  obtain ⟨x,hx⟩ := hK
  obtain ⟨T,hT,_⟩ := localSimplex isOpen_interior hx
  let E : Fin n → Sx d := fun i => if h : i.val < m then D ⟨i.val,h⟩ else T
  have he (i : Fin m) : E (Fin.castLE hmn i) = D i := by simp [E,i.isLt]
  refine ⟨E,?_,?_⟩
  · intro i
    by_cases hi : i.val < m
    · simpa [E,hi] using hD ⟨i.val,hi⟩
    · simp only [E,dif_neg hi]
      exact convexHull_min (by rintro _ ⟨j,rfl⟩; exact interior_subset (hT j)) K.convex'
  · apply le_trans (measure_mono (sdiff_subset_sdiff_right ?_)) hDt
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨Fin.castLE hmn i, by rwa [he]⟩

end OMA.S_mo_223126

open OMA.S_mo_223126 in
theorem OMA.solution : type_of% @OMA.S_mo_223126.main := by
  classical
  intro d K hK
  refine ⟨1,zero_lt_one,?_⟩
  intro ε hε _
  let t := ENNReal.ofReal ε * volume K.carrier
  have hv : 0 < volume K.carrier := by
    exact (isOpen_interior.measure_pos volume hK).trans_le (measure_mono interior_subset)
  have ht : 0 < t := pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr hε).ne' hv.ne')
  let S : Set ℕ := {m | ∃ D : Fin m → Sx d, Inscribed K.carrier D ∧ uncoveredVolume K.carrier D ≤ t}
  have hs : ∃ k, k ∈ S := existenceOfCover K ht
  let k := Nat.find hs
  have hk : k ∈ S := Nat.find_spec hs
  have hleast : IsLeast S k := ⟨hk, fun _ hm => Nat.find_min' hs hm⟩
  have hbad : {m : ℕ | t < (⨅ n : ℕ, gridDeficit K.carrier m n)} = Iio k := by
    ext m
    change t < (⨅ n : ℕ, gridDeficit K.carrier m n) ↔ m < k
    rw [← not_le, ← not_le]
    apply not_congr
    constructor
    · intro h
      obtain ⟨D,hD,hvD⟩ := minRealized (m := m) K hK
      exact hleast.2 (show m ∈ S from ⟨D,hD,hvD.trans h⟩)
    · intro h
      obtain ⟨D,hD,hDt⟩ := hk
      obtain ⟨E,hE,hEt⟩ := feasibleMono K hK h D hD hDt
      exact (gridUpper K hK E hE).trans hEt
  change IsLeast S (Set.ncard {m : ℕ | t < (⨅ n : ℕ, gridDeficit K.carrier m n)})
  rwa [hbad, Set.ncard_Iio_nat]