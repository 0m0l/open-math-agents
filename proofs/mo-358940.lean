import OMAStatements.S_mo_358940

open Set Metric MeasureTheory Measure Module
open scoped RealInnerProductSpace InnerProductSpace Pointwise ENNReal

namespace OMA
open S_mo_358940

noncomputable section

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

section Steiner
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private def plane (v : V) : Submodule ℝ V := (ℝ ∙ v)ᗮ

private def flip (v : V) : V ≃ₗᵢ[ℝ] V := (plane v).reflection

private def fiberPairs (v : V) (K : Set V) : Set (V × V) :=
  {p ∈ K ×ˢ K | p.1 - p.2 ∈ ℝ ∙ v}

private def steinerMap (v : V) : V × V →ₗ[ℝ] V :=
  (1 / 2 : ℝ) • (LinearMap.fst ℝ V V + (flip v).toLinearMap.comp (LinearMap.snd ℝ V V))

private def steiner (v : V) (K : Set V) : Set V := steinerMap v '' fiberPairs v K

private theorem steinerMap_apply (v : V) (p : V × V) :
    steinerMap v p = (1 / 2 : ℝ) • (p.1 + flip v p.2) := rfl

private theorem steiner_compact {v : V} {K : Set V} (hK : IsCompact K) :
    IsCompact (steiner v K) := by
  apply IsCompact.image _ (steinerMap v).continuous_of_finiteDimensional
  exact (hK.prod hK).inter_right
    ((Submodule.closed_of_finiteDimensional (ℝ ∙ v)).preimage (by fun_prop))

private theorem steiner_convex {v : V} {K : Set V} (hK : Convex ℝ K) :
    Convex ℝ (steiner v K) := by
  apply Convex.linear_image _ (steinerMap v)
  exact (hK.prod hK).inter <| (ℝ ∙ v).convex.linear_preimage
    (LinearMap.fst ℝ V V - LinearMap.snd ℝ V V)

private theorem steiner_dist {v : V} {K : Set V} {D : ℝ}
    (hK : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) :
    ∀ x ∈ steiner v K, ∀ y ∈ steiner v K, dist x y ≤ D := by
  rintro _ ⟨⟨a, b⟩, hp, rfl⟩ _ ⟨⟨c, d⟩, hq, rfl⟩
  change (a ∈ K ∧ b ∈ K) ∧ _ at hp
  change (c ∈ K ∧ d ∈ K) ∧ _ at hq
  have he : steinerMap v (a, b) - steinerMap v (c, d) =
      (1 / 2 : ℝ) • ((a - c) + flip v (b - d)) := by
    rw [← map_sub]; rfl
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  calc
    _ ≤ (1 / 2 : ℝ) * (‖a - c‖ + ‖flip v (b - d)‖) := by gcongr; exact norm_add_le _ _
    _ ≤ D := by
      rw [LinearIsometryEquiv.norm_map]
      have hac := hK a hp.1.1 c hq.1.1
      have hbd := hK b hp.1.2 d hq.1.2
      rw [dist_eq_norm] at hac hbd
      linarith

private theorem flip_apply {v : V} (hv : ‖v‖ = 1) (x : V) :
    flip v x = x - (2 * ⟪v, x⟫_ℝ) • v := by
  change ((ℝ ∙ v)ᗮ).reflection x = _
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp [hv, mul_smul, neg_sub, two_nsmul, two_smul ℝ]

private theorem steiner_swap {v : V} {K : Set V} {x : V} (hx : x ∈ steiner v K) :
    flip v x ∈ steiner v K := by
  rcases hx with ⟨⟨a, b⟩, hp, rfl⟩
  change (a ∈ K ∧ b ∈ K) ∧ a - b ∈ ℝ ∙ v at hp
  refine ⟨(b, a), ⟨⟨hp.1.2, hp.1.1⟩, ?_⟩, ?_⟩
  · change b - a ∈ ℝ ∙ v
    simpa only [neg_sub] using (ℝ ∙ v).neg_mem hp.2
  · simp [steinerMap_apply, flip, Submodule.reflection_reflection, add_comm]

private theorem steiner_preserves_flip {v w : V} {K : Set V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : ⟪w, v⟫_ℝ = 0) (hK : ∀ x ∈ K, flip w x ∈ K) :
    ∀ x ∈ steiner v K, flip w x ∈ steiner v K := by
  rintro _ ⟨⟨a, b⟩, hp, rfl⟩
  change (a ∈ K ∧ b ∈ K) ∧ a - b ∈ ℝ ∙ v at hp
  have hwv : ⟪v, w⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hfix : flip w v = v := by rw [flip_apply hw, hvw]; simp
  refine ⟨(flip w a, flip w b), ⟨⟨hK a hp.1.1, hK b hp.1.2⟩, ?_⟩, ?_⟩
  · change flip w a - flip w b ∈ ℝ ∙ v
    rw [← map_sub]
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hp.2
    rw [← hr, map_smul, hfix]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  · simp only [steinerMap_apply, map_smul, map_add]
    congr 2
    rw [flip_apply hv b, map_sub, map_smul, hfix, flip_apply hv (flip w b)]
    have hb : ⟪v, flip w b⟫_ℝ = ⟪v, b⟫_ℝ := by
      rw [flip_apply hw, inner_sub_right, real_inner_smul_right, hwv, mul_zero, sub_zero]
    rw [hb]

omit [FiniteDimensional ℝ V] in
private theorem lineIsometry {v : V} (hv : ‖v‖ = 1) (x : V) :
    Isometry (fun t : ℝ => x + t • v) := by
  apply Isometry.of_dist_eq
  intro a b
  simp [dist_eq_norm, ← sub_smul, norm_smul, hv]

omit [FiniteDimensional ℝ V] in
private theorem line_range (x v : V) :
    range (fun t : ℝ => x + t • v) = (AffineSubspace.mk' x (ℝ ∙ v) : Set V) := by
  ext y
  rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, (add_sub_cancel_left _ _).symm⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by change x + t • v = y; rw [ht]; abel⟩

private theorem line_section (x v : V) (K : Set V) :
    (fun t : ℝ => x + t • v) '' ((fun t : ℝ => x + t • v) ⁻¹' K) =
      K ∩ (AffineSubspace.mk' x (ℝ ∙ v) : Set V) := by
  rw [image_preimage_eq_inter_range, line_range]

private theorem steiner_fiber {v x : V} {K : Set V} (hv : ‖v‖ = 1) (hx : x ∈ plane v) :
    (fun t : ℝ => x + t • v) ⁻¹' steiner v K =
      (fun p : ℝ × ℝ => (p.1 - p.2) / 2) ''
        (((fun t : ℝ => x + t • v) ⁻¹' K) ×ˢ ((fun t : ℝ => x + t • v) ⁻¹' K)) := by
  have hfix : flip v x = x := Submodule.reflection_mem_subspace_eq_self hx
  have hneg : flip v v = -v := Submodule.reflection_orthogonalComplement_singleton_eq_neg v
  have he (a b : ℝ) : steinerMap v (x + a • v, x + b • v) = x + ((a - b) / 2) • v := by
    rw [steinerMap_apply]
    simp only [map_add, map_smul, hfix, hneg]
    module
  ext t
  change (x + t • v ∈ steiner v K) ↔ _
  constructor
  · rintro ⟨⟨a, b⟩, hp, hab⟩
    change (a ∈ K ∧ b ∈ K) ∧ a - b ∈ ℝ ∙ v at hp
    have hb : steinerMap v (a, b) - b ∈ ℝ ∙ v := by
      have hformula : steinerMap v (a, b) - b = (1 / 2 : ℝ) • (a - b) - ⟪v, b⟫_ℝ • v := by
        rw [steinerMap_apply, flip_apply hv]
        module
      rw [hformula]
      exact (ℝ ∙ v).sub_mem ((ℝ ∙ v).smul_mem _ hp.2)
        ((ℝ ∙ v).smul_mem _ (Submodule.mem_span_singleton_self v))
    have hb' : b - x ∈ ℝ ∙ v := by
      have hsub := (ℝ ∙ v).sub_mem ((ℝ ∙ v).smul_mem t (Submodule.mem_span_singleton_self v)) hb
      rwa [hab, show t • v - (x + t • v - b) = b - x by abel] at hsub
    have ha' : a - x ∈ ℝ ∙ v := by
      simpa only [sub_add_sub_cancel] using (ℝ ∙ v).add_mem hp.2 hb'
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp ha'
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hb'
    have has : x + s • v = a := by rw [hs, add_sub_cancel]
    have hbr : x + r • v = b := by rw [hr, add_sub_cancel]
    refine ⟨(s, r), ⟨?_, ?_⟩, ?_⟩
    · change x + s • v ∈ K
      rw [has]
      exact hp.1.1
    · change x + r • v ∈ K
      rw [hbr]
      exact hp.1.2
    · apply (lineIsometry hv x).injective
      change x + ((s - r) / 2) • v = x + t • v
      rwa [← he, has, hbr]
  · rintro ⟨⟨s, r⟩, hsr, rfl⟩
    refine ⟨(x + s • v, x + r • v), ⟨hsr, ?_⟩, he s r⟩
    change (x + s • v) - (x + r • v) ∈ ℝ ∙ v
    rw [add_sub_add_left_eq_sub, ← sub_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

private theorem compact_convex_real {J : Set ℝ} (hc : IsCompact J) (hv : Convex ℝ J)
    (hne : J.Nonempty) : ∃ a b : ℝ, a ≤ b ∧ J = Icc a b := by
  obtain ⟨a, ha, hamin⟩ := hc.exists_isMinOn hne continuousOn_id
  obtain ⟨b, hb, hbmax⟩ := hc.exists_isMaxOn hne continuousOn_id
  have hab : a ≤ b := hamin hb
  refine ⟨a, b, hab, subset_antisymm (fun y hy => ⟨hamin hy, hbmax hy⟩) ?_⟩
  simpa only [segment_eq_Icc hab] using hv.segment_subset ha hb

private theorem centered_interval_volume {J : Set ℝ} (hc : IsCompact J) (hv : Convex ℝ J) :
    volume ((fun p : ℝ × ℝ => (p.1 - p.2) / 2) '' (J ×ˢ J)) = volume J := by
  by_cases hne : J.Nonempty
  · obtain ⟨a, b, hab, rfl⟩ := compact_convex_real hc hv hne
    have heq : (fun p : ℝ × ℝ => (p.1 - p.2) / 2) '' (Icc a b ×ˢ Icc a b) =
        Icc ((a - b) / 2) ((b - a) / 2) := by
      ext t
      constructor
      · rintro ⟨⟨s, r⟩, ⟨hs, hr⟩, rfl⟩
        exact ⟨by linarith [hs.1, hr.2], by linarith [hs.2, hr.1]⟩
      · intro ht
        have hs : (a + b) / 2 + t ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hr : (a + b) / 2 - t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        exact ⟨(_, _), ⟨hs, hr⟩, by dsimp; ring⟩
    rw [heq, Real.volume_Icc, Real.volume_Icc]
    congr 1
    ring
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp

variable [MeasurableSpace V] [BorelSpace V]

private theorem steiner_volume {v : V} {K : Set V} (hv : ‖v‖ = 1) (hc : IsCompact K)
    (hK : Convex ℝ K) : volume (steiner v K) = volume K := by
  let P := AffineSubspace.mk' (0 : V) (plane v)
  have : Nonempty P := ⟨⟨0, by simp [P]⟩⟩
  have hdir : P.directionᗮ = ℝ ∙ v := by simp [P, plane, Submodule.orthogonal_orthogonal]
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hrank : finrank ℝ P.directionᗮ = 1 := by rw [hdir, finrank_span_singleton hv0]
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
    P.euclideanHausdorffMeasure_eq_lintegral (steiner_compact hc).isClosed.measurableSet,
    P.euclideanHausdorffMeasure_eq_lintegral hc.isClosed.measurableSet]
  simp only [hrank, hdir]
  congr 1
  funext x
  have hx : (x : V) ∈ plane v := by
    have h := (AffineSubspace.mem_mk').mp x.property
    simpa [P, vsub_eq_sub] using h
  rw [← line_section x.val v (steiner v K), ← line_section x.val v K,
    (lineIsometry hv x.val).euclideanHausdorffMeasure_image,
    (lineIsometry hv x.val).euclideanHausdorffMeasure_image, steiner_fiber hv hx]
  have hreal : (μHE[1] : Measure ℝ) = volume := by
    simpa using (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ))
  rw [hreal]
  apply centered_interval_volume
  · exact (lineIsometry hv x.val).isClosedEmbedding.isCompact_preimage hc
  · have heq : (fun t : ℝ => x.val + t • v) = AffineMap.lineMap x.val (x.val + v) := by
      funext t
      simp [AffineMap.lineMap_apply, add_comm]
    rw [heq]
    exact hK.affine_preimage _

end Steiner

private theorem volume_ball_scale (n : ℕ) [NeZero n] (x : E n) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) = ENNReal.ofReal (omega n * r ^ n) := by
  have hfin : volume (ball (0 : E n) 1) ≠ ∞ :=
    ne_of_lt ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top)
  rw [omega, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
    EuclideanSpace.volume_closedBall, EuclideanSpace.volume_ball]
  simp [← ENNReal.ofReal_pow hr, mul_comm]

private theorem omega_pos (n : ℕ) : 0 < omega n := by
  apply ENNReal.toReal_pos
  · exact (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne'
  · exact ne_of_lt ((measure_mono ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : E n) 1).measure_lt_top)

private theorem symmetrize {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (E n))
    {K : Set (E n)} {D : ℝ} (hc : IsCompact K) (hK : Convex ℝ K)
    (hd : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) (I : Finset (Fin n)) :
    ∃ B : Set (E n), IsCompact B ∧ Convex ℝ B ∧ volume B = volume K ∧
      (∀ x ∈ B, ∀ y ∈ B, dist x y ≤ D) ∧
      (∀ i ∈ I, ∀ x ∈ B, flip (b i) x ∈ B) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨K, hc, hK, rfl, hd, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨B, hcB, hB, hvol, hdB, hb⟩ := ih
    have hv (j : Fin n) : ‖b j‖ = 1 := b.orthonormal.norm_eq_one j
    refine ⟨steiner (b i) B, steiner_compact hcB, steiner_convex hB,
      (steiner_volume (hv i) hcB hB).trans hvol, steiner_dist hdB, ?_⟩
    intro j hj x hx
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact steiner_swap hx
    · have hji : j ≠ i := fun e => hi (e ▸ hj)
      exact steiner_preserves_flip (hv i) (hv j) (b.orthonormal.inner_eq_zero hji) (hb j hj) x hx

private theorem neg_mem_of_flips {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (E n))
    {K : Set (E n)} (hf : ∀ i, ∀ x ∈ K, flip (b i) x ∈ K) {x : E n} (hx : x ∈ K) : -x ∈ K := by
  classical
  have hmem (I : Finset (Fin n)) :
      x - ∑ i ∈ I, (2 * ⟪b i, x⟫_ℝ) • b i ∈ K := by
    induction I using Finset.induction_on with
    | empty => simpa using hx
    | @insert j I hj ih =>
      have hor : ⟪b j, ∑ i ∈ I, (2 * ⟪b i, x⟫_ℝ) • b i⟫_ℝ = 0 := by
        rw [inner_sum]
        apply Finset.sum_eq_zero
        intro i hi
        rw [real_inner_smul_right, b.orthonormal.inner_eq_zero (show j ≠ i by rintro rfl; exact hj hi), mul_zero]
      have h := hf j _ ih
      rw [flip_apply (b.orthonormal.norm_eq_one j), inner_sub_right, hor, sub_zero] at h
      rw [Finset.sum_insert hj]
      convert h using 1
      abel
  have he : (∑ i : Fin n, ⟪b i, x⟫_ℝ • b i) = x := by
    simpa [b.repr_apply_apply] using b.sum_repr x
  convert hmem Finset.univ using 1
  simp only [← smul_smul, ← Finset.smul_sum, he]
  module

/-- The isodiametric inequality by successive orthogonal Steiner symmetrizations. -/
private theorem isodiametric {n : ℕ} [NeZero n] {K : Set (E n)} {D : ℝ} (hD : 0 ≤ D)
    (hc : IsCompact K) (hK : Convex ℝ K) (hd : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) :
    volume K ≤ ENNReal.ofReal (omega n * (D / 2) ^ n) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨B, _, _, hvol, hdB, hB⟩ := symmetrize b hc hK hd Finset.univ
  have hsub : B ⊆ closedBall 0 (D / 2) := by
    intro x hx
    have h := hdB x hx (-x) (neg_mem_of_flips b (fun i => hB i (Finset.mem_univ _)) hx)
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ x, norm_smul, Real.norm_eq_abs, abs_of_nonneg] at h
    · rw [mem_closedBall, dist_zero_right]
      linarith
    · norm_num
  rw [← hvol, ← volume_ball_scale n 0 (by positivity : 0 ≤ D / 2)]
  exact measure_mono hsub

private def ballFraction (n : ℕ) : ℝ := omega n / 2 ^ n

private theorem ballFraction_pos (n : ℕ) : 0 < ballFraction n := div_pos (omega_pos n) (by positivity)

private theorem hausdorff_ge_volume (n : ℕ) [NeZero n] :
    ENNReal.ofReal ((ballFraction n)⁻¹) • (volume : Measure (E n)) ≤ μH[(n : ℝ)] := by
  apply le_hausdorffMeasure _ _ 1 (by norm_num)
  intro s hs
  have hst : ediam s ≠ ∞ := ne_of_lt (hs.trans_lt (by simp))
  let K := closure (convexHull ℝ s)
  have he : ediam K = ediam s := by simp [K, Metric.ediam_closure, convexHull_ediam]
  have hb : Bornology.IsBounded K := Metric.isBounded_iff_ediam_ne_top.mpr (he ▸ hst)
  have hc : IsCompact K := isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hb⟩
  have hdi : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ (ediam s).toReal := by
    simpa only [Metric.diam, he] using (fun x hx y hy => dist_le_diam_of_mem hb hx hy :
      ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ Metric.diam K)
  have hv := isodiametric ENNReal.toReal_nonneg hc (convex_convexHull ℝ s).closure hdi
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.rpow_natCast]
  calc
    _ ≤ ENNReal.ofReal ((ballFraction n)⁻¹) * volume K :=
      mul_le_mul_right (measure_mono ((subset_convexHull ℝ s).trans subset_closure)) _
    _ ≤ ENNReal.ofReal ((ballFraction n)⁻¹) *
        ENNReal.ofReal (omega n * ((ediam s).toReal / 2) ^ n) := mul_le_mul_right hv _
    _ = ediam s ^ n := by
      have hreal : (ballFraction n)⁻¹ * (omega n * ((ediam s).toReal / 2) ^ n) =
          (ediam s).toReal ^ n := by
        unfold ballFraction
        rw [div_pow]
        field_simp [(omega_pos n).ne']
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (ballFraction_pos n).le), hreal,
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hst]

section Sections
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private def euclideanChart {m : ℕ} (hm : finrank ℝ V = m) : E m ≃ₗᵢ[ℝ] V :=
  ((stdOrthonormalBasis ℝ V).reindex (finCongr hm)).repr.symm

private def slice (K : Set V) (v : V) (t : ℝ) : Set V := K ∩ {x | ⟪v, x⟫_ℝ = t}

private theorem slice_eq_affine {K : Set V} {v : V} (hv : ‖v‖ = 1) (t : ℝ) :
    slice K v t = K ∩ (AffineSubspace.mk' (t • v) (plane v) : Set V) := by
  ext x
  simp [slice, AffineSubspace.mem_mk', plane, vsub_eq_sub,
    Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, real_inner_smul_right,
    hv, sub_eq_zero]

private theorem slice_rank {v : V} (hv : ‖v‖ = 1) : finrank ℝ (plane v) = finrank ℝ V - 1 :=
  by
    have hv0 : v ≠ 0 := by intro h; simp [h] at hv
    unfold plane
    rw [← (ℝ ∙ v).finrank_add_finrank_orthogonal, finrank_span_singleton hv0, Nat.add_sub_cancel_left]

private theorem slice_image {v : V} (hv : ‖v‖ = 1) (K : Set V) (t : ℝ) :
    (fun z : plane v => t • v + (z : V)) '' ((fun z : plane v => t • v + (z : V)) ⁻¹' K) =
      slice K v t := by
  rw [image_preimage_eq_inter_range, slice_eq_affine hv]
  congr 1
  ext x
  simp only [mem_range, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
  constructor
  · rintro ⟨z, rfl⟩
    simp
  · intro hx
    exact ⟨⟨x - t • v, hx⟩, by simp⟩

private theorem slice_isometry (v : V) (t : ℝ) :
    Isometry (fun z : plane v => t • v + (z : V)) := by
  apply Isometry.of_dist_eq
  intro a b
  exact dist_add_left _ _ _

variable [MeasurableSpace V] [BorelSpace V]

private theorem volume_slice_integral {K : Set V} (hK : MeasurableSet K) {v : V} (hv : ‖v‖ = 1) :
    volume K = ∫⁻ t : ℝ, μHE[finrank ℝ V - 1] (slice K v t) := by
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hnorm : ‖v‖ₑ = 1 := by
    rw [enorm_eq_nnnorm, ← ENNReal.coe_one, ENNReal.coe_inj]
    exact NNReal.eq hv
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
    EuclideanGeometry.euclideanHausdorffMeasure_eq_lintegral (0 : V) hv0 hK, hnorm, one_mul]
  simp only [vadd_eq_add, add_zero, slice_eq_affine hv, plane]

private theorem slice_measures {n : ℕ} [NeZero (n - 1)] {K : Set (E n)} (hK : IsCompact K)
    {v : E n} (hv : ‖v‖ = 1) (t : ℝ) :
    μH[((n - 1 : ℕ) : ℝ)] (slice K v t) ≠ ∞ ∧
      ENNReal.ofReal ((ballFraction (n - 1))⁻¹) * μHE[n - 1] (slice K v t) ≤
        μH[((n - 1 : ℕ) : ℝ)] (slice K v t) := by
  let e : E (n - 1) ≃ₗᵢ[ℝ] plane v := euclideanChart (by simpa using slice_rank hv)
  let f : E (n - 1) → E n := fun x => t • v + (e x : E n)
  have hf : Isometry f := (slice_isometry v t).comp e.isometry
  have hh : f '' (f ⁻¹' K) = slice K v t := by
    rw [← slice_image hv K t, image_preimage_eq_inter_range, image_preimage_eq_inter_range]
    congr 1
    exact e.surjective.range_comp (fun z : plane v => t • v + (z : E n))
  rw [← hh, hf.hausdorffMeasure_image (Or.inl (by positivity)), hf.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  refine ⟨(hf.isClosedEmbedding.isCompact_preimage hK).measure_lt_top.ne, ?_⟩
  simpa only [Measure.smul_apply, smul_eq_mul] using
    (Measure.le_iff'.mp (hausdorff_ge_volume (n - 1))) _

private theorem slice_norm_bound {n : ℕ} (hn : 2 ≤ n) {K : Set (E n)} (hK : IsCompact K)
    {v : E n} (hv : ‖v‖ = 1) (t : ℝ) {M : ℝ} (hM : sec K v t ≤ M) :
    μHE[n - 1] (slice K v t) ≤ ENNReal.ofReal (ballFraction (n - 1) * M) := by
  have : NeZero (n - 1) := ⟨by omega⟩
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  obtain ⟨hfin, hle⟩ := slice_measures hK hv t
  have hm : μH[((n - 1 : ℕ) : ℝ)] (slice K v t) ≤ ENNReal.ofReal M := by
    unfold sec at hM
    rw [← hcast] at hM
    exact (ENNReal.ofReal_toReal hfin).symm.le.trans (ENNReal.ofReal_le_ofReal hM)
  have hb := ballFraction_pos (n - 1)
  have h := mul_le_mul_right (hle.trans hm) (ENNReal.ofReal (ballFraction (n - 1)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul hb.le, mul_inv_cancel₀ hb.ne', ENNReal.ofReal_one,
    one_mul, ← ENNReal.ofReal_mul hb.le] at h
  exact h

private theorem slice_closedBall {n : ℕ} [NeZero (n - 1)] {v : E n} (hv : ‖v‖ = 1)
    (c : E n) {r : ℝ} (hr : 0 ≤ r) :
    μHE[n - 1] (slice (closedBall c r) v ⟪v, c⟫_ℝ) =
      ENNReal.ofReal (omega (n - 1) * r ^ (n - 1)) := by
  let e : E (n - 1) ≃ₗᵢ[ℝ] plane v := euclideanChart (by simpa using slice_rank hv)
  let f : E (n - 1) → E n := fun x => c + (e x : E n)
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro a b
    change dist (c + (e a : E n)) (c + (e b : E n)) = dist a b
    rw [dist_add_left]
    exact e.dist_map a b
  have he : f '' closedBall 0 r = slice (closedBall c r) v ⟪v, c⟫_ℝ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      constructor
      · have hh := hf.dist_eq y 0
        simpa [f, mem_closedBall, ← hh] using hy
      · have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e y).property
        simp [f, inner_add_right, h]
    · rintro ⟨hx, hxc⟩
      have hz : x - c ∈ plane v := by
        change ⟪v, x⟫_ℝ = ⟪v, c⟫_ℝ at hxc
        simp [plane, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hxc]
      obtain ⟨y, hy⟩ := e.surjective ⟨x - c, hz⟩
      have hfy : f y = x := by simp [f, hy]
      refine ⟨y, ?_, hfy⟩
      rw [mem_closedBall, ← hf.dist_eq, hfy]
      simpa [f] using hx
  rw [← he, hf.euclideanHausdorffMeasure_image, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    volume_ball_scale _ _ hr]

end Sections

section Centroid
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private theorem map_inner_le {K : Set V} (hK : MeasurableSet K) {v : V} (hv : ‖v‖ = 1)
    {M : ℝ} (hM : ∀ t, μHE[finrank ℝ V - 1] (slice K v t) ≤ ENNReal.ofReal M) :
    Measure.map (fun x => ⟪v, x⟫_ℝ) (volume.restrict K) ≤ ENNReal.ofReal M • volume := by
  have hm : Measurable (fun x => ⟪v, x⟫_ℝ) := by fun_prop
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), inter_comm,
    volume_slice_integral (hK.inter (hm hs)) hv, Measure.smul_apply, smul_eq_mul]
  calc
    _ ≤ ∫⁻ t : ℝ, s.indicator (fun _ => ENNReal.ofReal M) t := by
      apply lintegral_mono
      intro t
      by_cases ht : t ∈ s
      · rw [indicator_of_mem ht]
        exact (measure_mono (by intro x hx; exact ⟨hx.1.1, hx.2⟩)).trans (hM t)
      · rw [indicator_of_notMem ht]
        have he : slice (K ∩ (fun x => ⟪v, x⟫_ℝ) ⁻¹' s) v t = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          rintro x ⟨⟨_, hx⟩, hxt⟩
          exact ht (show t ∈ s from hxt ▸ hx)
        simp [he]
    _ = _ := by rw [lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ]

private theorem centroid_support {K : Set V} (hc : IsCompact K) {M : ℝ} (hM : 0 < M)
    {v : V} (hv : ‖v‖ = 1) (hcap : ∀ t, μHE[finrank ℝ V - 1] (slice K v t) ≤ ENNReal.ofReal M)
    {b : ℝ} (hb : ∀ x ∈ K, ⟪v, x⟫_ℝ ≤ b) (hvol : 0 < (volume K).toReal) :
    ⟪v, (volume K).toReal⁻¹ • (∫ x in K, x)⟫_ℝ + (volume K).toReal / M / 2 ≤ b := by
  let W := (volume K).toReal
  let L := W / M
  let l := b - L
  let g : ℝ → ℝ := (Icc l b).indicator (fun t => t - l)
  let ν := Measure.map (fun x => ⟪v, x⟫_ℝ) (volume.restrict K)
  have hL : 0 < L := div_pos hvol hM
  have hl : l ≤ b := by dsimp [l]; linarith
  have hg : Integrable g (volume : Measure ℝ) :=
    ((continuous_id.sub continuous_const).continuousOn.integrableOn_compact (μ := volume)
      (isCompact_Icc : IsCompact (Icc l b))).integrable_indicator measurableSet_Icc
  have hg' : Integrable g (ENNReal.ofReal M • volume) := hg.smul_measure ENNReal.ofReal_ne_top
  have hle : ν ≤ ENNReal.ofReal M • volume := map_inner_le hc.isClosed.measurableSet hv hcap
  have hmap := integral_map (μ := volume.restrict K) (φ := fun x => ⟪v, x⟫_ℝ) (f := g)
    (by fun_prop) (hg'.mono_measure hle).aestronglyMeasurable
  have hlow : ∀ x ∈ K, ⟪v, x⟫_ℝ - l ≤ g ⟪v, x⟫_ℝ := by
    intro x hx
    by_cases h : l ≤ ⟪v, x⟫_ℝ
    · dsimp [g]
      rw [indicator_of_mem (show ⟪v, x⟫_ℝ ∈ Icc l b from ⟨h, hb x hx⟩)]
    · dsimp [g]
      rw [indicator_of_notMem (by exact fun ht => h ht.1)]
      linarith
  have hid : IntegrableOn (fun x : V => x) K := continuous_id.continuousOn.integrableOn_compact hc
  have hf : IntegrableOn (fun x : V => ⟪v, x⟫_ℝ) K :=
    ((innerSL ℝ v).continuous.continuousOn.integrableOn_compact hc)
  have hconst : IntegrableOn (fun _ : V => l) K :=
    continuous_const.continuousOn.integrableOn_compact hc
  have hbound : (∫ x in K, (⟪v, x⟫_ℝ - l)) ≤ ∫ t, g t ∂(ENNReal.ofReal M • volume) := by
    calc
      _ ≤ ∫ x in K, g ⟪v, x⟫_ℝ :=
        setIntegral_mono_on (hf.sub hconst) ((hg'.mono_measure hle).comp_aemeasurable (by fun_prop))
          hc.isClosed.measurableSet hlow
      _ = ∫ t, g t ∂ν := hmap.symm
      _ ≤ _ := integral_mono_measure hle (Filter.Eventually.of_forall (fun t => by
        by_cases ht : t ∈ Icc l b
        · simpa [g, ht] using sub_nonneg.mpr ht.1
        · simp [g, ht])) hg'
  have htri : (∫ t, g t ∂(ENNReal.ofReal M • volume)) = M * (L ^ 2 / 2) := by
    dsimp [g]
    rw [integral_smul_measure, ENNReal.toReal_ofReal hM.le, smul_eq_mul,
      integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hl,
      intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := fun _ => l)
        (continuous_id.intervalIntegrable l b) (continuous_const.intervalIntegrable l b),
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    dsimp [l]
    ring
  rw [htri, integral_sub hf hconst, setIntegral_const, smul_eq_mul] at hbound
  have hh := (innerSL ℝ v).integral_comp_comm hid
  change (∫ x in K, ⟪v, x⟫_ℝ) = ⟪v, ∫ x in K, x⟫_ℝ at hh
  rw [hh] at hbound
  rw [real_inner_smul_right]
  change ⟪v, ∫ x in K, x⟫_ℝ - W * l ≤ M * (L ^ 2 / 2) at hbound
  have hWL : M * L = W := by dsimp [L]; field_simp
  have ht : M * (L ^ 2 / 2) = W * (L / 2) := by rw [← hWL]; ring
  rw [ht] at hbound
  change W⁻¹ * ⟪v, ∫ x in K, x⟫_ℝ + L / 2 ≤ b
  have hupper : ⟪v, ∫ x in K, x⟫_ℝ / W ≤ b - L / 2 := by
    apply (div_le_iff₀ hvol).mpr
    dsimp [l] at hbound
    nlinarith only [hbound]
  rw [← div_eq_inv_mul]
  linarith

/-- A uniform upper bound on the section volumes gives an inscribed ball about the centroid. -/
private theorem centroid_ball {K : Set V} (hc : IsCompact K) (hK : Convex ℝ K)
    {M : ℝ} (hM : 0 < M) (hvol : 0 < (volume K).toReal)
    (hcap : ∀ v : V, ‖v‖ = 1 → ∀ t, μHE[finrank ℝ V - 1] (slice K v t) ≤ ENNReal.ofReal M) :
    ∃ c : V, closedBall c ((volume K).toReal / M / 2) ⊆ K := by
  let c : V := (volume K).toReal⁻¹ • (∫ x in K, x)
  refine ⟨c, ?_⟩
  intro y hy
  by_contra hyK
  obtain ⟨f, b, hb, hyb⟩ := geometric_hahn_banach_closed_point hK hc.isClosed hyK
  let w : V := (InnerProductSpace.toDual ℝ V).symm f
  have hw (x : V) : ⟪w, x⟫_ℝ = f x := InnerProductSpace.toDual_symm_apply
  have hne : w ≠ 0 := by
    intro hzero
    have hb0 : b < 0 := by simpa [← hw y, hzero] using hyb
    have hneK : K.Nonempty := by
      by_contra! h
      simp [h] at hvol
    obtain ⟨x, hx⟩ := hneK
    have := hb x hx
    rw [← hw, hzero, inner_zero_left] at this
    linarith
  let v : V := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have hvw (x : V) : ⟪v, x⟫_ℝ = f x / ‖w‖ := by
    dsimp [v]
    rw [real_inner_smul_left, hw, div_eq_inv_mul]
  have hs : ⟪v, c⟫_ℝ + (volume K).toReal / M / 2 ≤ b / ‖w‖ :=
    centroid_support hc hM hv (hcap v hv)
      (fun x hx => by rw [hvw]; exact div_le_div_of_nonneg_right (hb x hx).le (norm_nonneg w)) hvol
  have hdist : ‖y - c‖ ≤ (volume K).toReal / M / 2 := by simpa [mem_closedBall, dist_eq_norm] using hy
  have hl := real_inner_le_norm v (y - c)
  rw [hv, one_mul, inner_sub_right] at hl
  have hy' : b / ‖w‖ < ⟪v, y⟫_ℝ := by rw [hvw]; exact div_lt_div_of_pos_right hyb (norm_pos_iff.mpr hne)
  linarith

end Centroid

private theorem exists_perp {n : ℕ} (hn : 2 ≤ n) (w : E n) :
    ∃ v : E n, ‖v‖ = 1 ∧ ⟪w, v⟫_ℝ = 0 := by
  by_cases hw : w = 0
  · exact ⟨EuclideanSpace.basisFun (Fin n) ℝ ⟨0, by omega⟩,
      (EuclideanSpace.basisFun _ _).orthonormal.norm_eq_one _, by simp [hw]⟩
  · have hr : finrank ℝ (plane w) = n - 1 := by
      unfold plane
      rw [← Nat.add_sub_cancel_left 1 (finrank ℝ (ℝ ∙ w)ᗮ), ← finrank_span_singleton (K := ℝ) hw,
        Submodule.finrank_add_finrank_orthogonal, finrank_euclideanSpace_fin]
    let e : E (n - 1) ≃ₗᵢ[ℝ] plane w := euclideanChart hr
    let b := EuclideanSpace.basisFun (Fin (n - 1)) ℝ
    let v := e (b ⟨0, by omega⟩)
    exact ⟨v.val, (e.norm_map _).trans (b.orthonormal.norm_eq_one _),
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property⟩

private theorem omega_one : omega 1 = 2 := by
  rw [omega, InnerProductSpace.volume_ball_of_dim_odd (k := 0) (by simp)]
  norm_num

private theorem omega_two : omega 2 = Real.pi := by
  rw [omega, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal Real.pi_pos.le]

private theorem omega_three : omega 3 = 4 * Real.pi / 3 := by
  rw [omega, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  ring

private theorem omega_step {n : ℕ} (hn : 0 < n) :
    omega (n + 2) = 2 * Real.pi / (n + 2) * omega n := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (n + 2) := ⟨by omega⟩
  simp only [omega, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  rw [Nat.cast_add, Nat.cast_ofNat, pow_add, Real.sq_sqrt Real.pi_pos.le,
    show ((n : ℝ) + 2) / 2 + 1 = (n / 2 + 1) + 1 by ring,
    Real.Gamma_add_one (by positivity)]
  field_simp [Real.Gamma_pos_of_pos (show (0 : ℝ) < n / 2 + 1 by positivity) |>.ne']

private theorem ballFraction_step {n : ℕ} (hn : 0 < n) :
    ballFraction (n + 2) = Real.pi / (2 * (n + 2)) * ballFraction n := by
  unfold ballFraction
  rw [omega_step hn, pow_add]
  field_simp

private theorem ballFraction_large (n : ℕ) (hn : 4 ≤ n) :
    ballFraction (n - 1) ^ 2 ≤ ballFraction n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h4 : n = 4
    · subst n
      change ballFraction 3 ^ 2 ≤ ballFraction (2 + 2)
      rw [show ballFraction 4 = _ from ballFraction_step (n := 2) (by omega)]
      unfold ballFraction
      rw [omega_two, omega_three]
      norm_num
      nlinarith [sq_nonneg Real.pi]
    by_cases h5 : n = 5
    · subst n
      change ballFraction (2 + 2) ^ 2 ≤ ballFraction (3 + 2)
      rw [show ballFraction 4 = _ from ballFraction_step (n := 2) (by omega),
        show ballFraction 5 = _ from ballFraction_step (n := 3) (by omega)]
      unfold ballFraction
      rw [omega_two, omega_three]
      norm_num
      have hp := Real.pi_lt_four
      nlinarith [mul_nonneg (sq_nonneg Real.pi) (show 0 ≤ 16 - Real.pi ^ 2 by nlinarith [Real.pi_pos])]
    have hprevious := ih (n - 2) (by omega) (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have hk : 1 ≤ k := by omega
    have he : k + 3 - 1 = k + 2 := by omega
    have he' : k + 3 - 2 = k + 1 := by omega
    rw [he', show k + 1 - 1 = k by omega] at hprevious
    rw [he, show k + 3 = (k + 1) + 2 by omega,
      ballFraction_step (Nat.zero_lt_of_lt (by omega : 0 < k + 1)), ballFraction_step (by omega)]
    have hs : (Real.pi / (2 * (k + 2))) ^ 2 ≤ Real.pi / (2 * ((k + 1) + 2)) := by
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hp := Real.pi_lt_four
      have hp0 := Real.pi_pos
      have h₁ : 0 < (2 : ℝ) * (k + 2) := by positivity
      have h₂ : 0 < (2 : ℝ) * ((k + 1) + 2) := by positivity
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos h₁) h₂]
      have hi : Real.pi * (k + 3) ≤ 2 * (k + 2) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) (show 0 ≤ (k : ℝ) + 3 by positivity),
          sq_nonneg (k : ℝ)]
      convert mul_le_mul_of_nonneg_left hi (show 0 ≤ 2 * Real.pi by positivity) using 1 <;> ring
    push_cast
    rw [mul_pow]
    exact mul_le_mul hs hprevious (by positivity) (by positivity)

private theorem volume_two_le_of_slices {K : Set (E 2)} (hc : IsCompact K) (hK : Convex ℝ K)
    {M : ℝ} (hM : 0 ≤ M) (hcap : ∀ v : E 2, ‖v‖ = 1 → ∀ t, sec K v t ≤ M) :
    volume K ≤ ENNReal.ofReal (omega 2 * (M / 2) ^ 2) := by
  apply isodiametric hM hc hK
  intro x hx y hy
  obtain ⟨v, hv, hp⟩ := exists_perp (by norm_num : 2 ≤ 2) (x - y)
  have he : ⟪v, x⟫_ℝ = ⟪v, y⟫_ℝ := by
    rw [real_inner_comm, inner_sub_right, sub_eq_zero] at hp
    exact hp
  have hsub : segment ℝ x y ⊆ slice K v ⟪v, x⟫_ℝ := by
    rw [segment_eq_image]
    rintro z ⟨t, ht, rfl⟩
    refine ⟨hK hx hy (by linarith [ht.2]) ht.1 (by ring), ?_⟩
    change ⟪v, (1 - t) • x + t • y⟫_ℝ = ⟪v, x⟫_ℝ
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ← he]
    ring
  have hfinite := (slice_measures hc hv ⟪v, x⟫_ℝ).1
  norm_num at hfinite
  have hle : edist x y ≤ μH[1] (slice K v ⟪v, x⟫_ℝ) := by
    rw [← hausdorffMeasure_segment]
    exact measure_mono hsub
  have hh := ENNReal.toReal_mono hfinite hle
  have hm := hcap v hv ⟪v, x⟫_ℝ
  unfold sec at hm
  norm_num at hm
  simpa only [dist_edist] using hh.trans hm

section Three

private theorem pair_norm_sq {v w : E 3} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : ⟪v, w⟫_ℝ = 0) (a b : ℝ) :
    ‖a • v + b • w‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hwv : ⟪w, v⟫_ℝ = 0 := by rwa [real_inner_comm]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hvw, hwv, real_inner_self_eq_norm_sq]
  simp [norm_smul, hv, hw, Real.norm_eq_abs, sq_abs]

private theorem pair_area {v w : E 3} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : ⟪v, w⟫_ℝ = 0) :
    ∃ u : E 3, ‖u‖ = 1 ∧ ∀ T : Set (ℝ × ℝ),
      (fun p : ℝ × ℝ => p.1 • v + p.2 • w) '' T ⊆ {x | ⟪u, x⟫_ℝ = 0} ∧
      μHE[2] ((fun p : ℝ × ℝ => p.1 • v + p.2 • w) '' T) = volume T := by
  classical
  let S : Finset (E 3) := {v, w}
  let P : Submodule ℝ (E 3) := Submodule.span ℝ (S : Set (E 3))
  have hdim : finrank ℝ P ≤ 2 := (finrank_span_finset_le_card (R := ℝ) S).trans Finset.card_le_two
  have hdim' := P.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hdim'
  let e := stdOrthonormalBasis ℝ Pᗮ
  let u := e ⟨0, by omega⟩
  refine ⟨u.val, e.orthonormal.norm_eq_one _, fun T => ⟨?_, ?_⟩⟩
  · rintro x ⟨p, hp, rfl⟩
    have hvP : v ∈ P := Submodule.subset_span (by simp [S])
    have hwP : w ∈ P := Submodule.subset_span (by simp [S])
    have h := u.property _ (P.add_mem (P.smul_mem p.1 hvP) (P.smul_mem p.2 hwP))
    exact (real_inner_comm _ _).trans h
  · let f : WithLp 2 (ℝ × ℝ) → E 3 := fun p => p.fst • v + p.snd • w
    have hf : Isometry f := by
      apply Isometry.of_dist_eq
      intro a b
      rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      have he : f a - f b = (a.fst - b.fst) • v + (a.snd - b.snd) • w := by
        dsimp [f]
        module
      rw [he, pair_norm_sq hv hw hvw]
      simp [Real.norm_eq_abs, sq_abs]
    have hT : (fun p : ℝ × ℝ => p.1 • v + p.2 • w) '' T = f '' (WithLp.ofLp ⁻¹' T) := by
      change (fun p => f (WithLp.toLp 2 p)) '' T = _
      rw [← image_image]
      congr 1
      exact (MeasurableEquiv.toLp 2 (ℝ × ℝ)).toEquiv.image_eq_preimage_symm T
    have hfin : finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
      rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod]
      norm_num
    rw [hT, hf.euclideanHausdorffMeasure_image, ← hfin,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    exact (WithLp.volume_preserving_ofLp ℝ ℝ).measure_preimage_equiv (f := (MeasurableEquiv.toLp 2 _).symm) T

private theorem triangle_rectangle_area {K : Set (E 3)} (hK : Convex ℝ K)
    {r : ℝ} (hr : 0 < r) (hball : closedBall 0 r ⊆ K) {x : E 3} (hx : x ∈ K)
    (hx0 : x ≠ 0) : ∃ u : E 3, ‖u‖ = 1 ∧
      ENNReal.ofReal (r * ‖x‖ + (24 / 25) * r ^ 2) ≤ μHE[2] (slice K u 0) := by
  let s := ‖x‖
  have hs : 0 < s := norm_pos_iff.mpr hx0
  let v : E 3 := s⁻¹ • x
  have hv : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hs.ne']
  have hvx : s • v = x := by dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  obtain ⟨w, hw, hvw⟩ := exists_perp (by norm_num : 2 ≤ 3) v
  obtain ⟨u, hu, harea⟩ := pair_area hv hw hvw
  let T : Set (ℝ × ℝ) := {p | p.1 ∈ Ioc 0 s ∧ |p.2| ≤ r * (1 - p.1 / s)}
  let D : Set (ℝ × ℝ) := Icc (-3 * r / 5) 0 ×ˢ Icc (-4 * r / 5) (4 * r / 5)
  let f : ℝ × ℝ → E 3 := fun p => p.1 • v + p.2 • w
  have hT : f '' T ⊆ K := by
    rintro z ⟨⟨a, b⟩, ⟨⟨ha, ha'⟩, hb⟩, rfl⟩
    have ha0 : 0 ≤ a / s := div_nonneg ha.le hs.le
    have ha1 : a / s ≤ 1 := (div_le_one₀ hs).mpr ha'
    by_cases he : a / s = 1
    · have haS : a = s := (div_eq_iff hs.ne').mp he |>.trans (one_mul _)
      have hb0 : b = 0 := by
        rw [he, sub_self, mul_zero] at hb
        exact abs_nonpos_iff.mp hb
      simpa [f, haS, hb0, hvx] using hx
    · have ht : 0 < 1 - a / s := by exact sub_pos.mpr (lt_of_le_of_ne ha1 he)
      have hy : (b / (1 - a / s)) • w ∈ closedBall (0 : E 3) r := by
        rw [mem_closedBall, dist_zero_right, norm_smul, hw, mul_one, Real.norm_eq_abs, abs_div,
          abs_of_pos ht, div_le_iff₀ ht]
        exact hb
      have hh := hK (hball hy) hx ht.le ha0 (by ring : 1 - a / s + a / s = 1)
      have hb' : (1 - a / s) * (b / (1 - a / s)) = b := mul_div_cancel₀ _ ht.ne'
      have ha'': a / s * s = a := by field_simp
      rw [smul_smul, hb', ← hvx, smul_smul, ha'', add_comm] at hh
      exact hh
  have hD : f '' D ⊆ K := by
    rintro z ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    apply hball
    rw [mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) hr.le]
    change ‖a • v + b • w‖ ^ 2 ≤ r ^ 2
    rw [pair_norm_sq hv hw hvw]
    have ha' : |a| ≤ 3 * r / 5 := abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hb' : |b| ≤ 4 * r / 5 := abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
    have hal := pow_le_pow_left₀ (abs_nonneg _) ha' 2
    have hbl := pow_le_pow_left₀ (abs_nonneg _) hb' 2
    rw [sq_abs] at hal hbl
    nlinarith only [hal, hbl]
  have hTm : MeasurableSet T := by
    apply ((measurable_fst measurableSet_Ioc).inter _)
    exact measurableSet_le (measurable_snd.abs) (by fun_prop)
  have hDm : MeasurableSet D := measurableSet_Icc.prod measurableSet_Icc
  have hdj : Disjoint T D := Set.disjoint_left.mpr (by
    rintro ⟨a,b⟩ ⟨ha, _⟩ ⟨hd, _⟩; exact ha.1.not_ge hd.2)
  have htv : volume T = ENNReal.ofReal (r * s) := by
    let b : ℝ → ℝ := fun a => r * (1 - a / s)
    have he (a : ℝ) : volume (Prod.mk a ⁻¹' T) =
        (Ioc 0 s).indicator (fun z => ENNReal.ofReal (b z - -b z)) a := by
      by_cases ha : a ∈ Ioc 0 s
      · have hh : Prod.mk a ⁻¹' T = Icc (-b a) (b a) := by
          ext z
          change (a ∈ Ioc 0 s ∧ |z| ≤ b a) ↔ _
          simp [ha, abs_le]
        rw [hh, Real.volume_Icc, indicator_of_mem ha]
      · have hh : Prod.mk a ⁻¹' T = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          exact fun z hz => ha hz.1
        rw [hh, measure_empty, indicator_of_notMem ha]
    rw [Measure.volume_eq_prod, Measure.prod_apply hTm]
    simp_rw [he]
    rw [lintegral_indicator measurableSet_Ioc]
    have hcont : Continuous fun a => b a - -b a := by dsimp [b]; fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal (hcont.intervalIntegrable 0 s).1 (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with a ha
      have hb : 0 ≤ b a := mul_nonneg hr.le (sub_nonneg.mpr ((div_le_one₀ hs).mpr ha.2))
      change 0 ≤ b a - -b a
      linarith only [hb])]
    congr 1
    rw [← intervalIntegral.integral_of_le hs.le]
    have ha : (fun a => b a - -b a) = fun a => (2 * r) - (2 * r / s) * a := by
      funext a
      dsimp [b]
      ring
    rw [ha, intervalIntegral.integral_sub (f := fun _ => 2 * r) (g := fun a => (2 * r / s) * a)
      (continuous_const.intervalIntegrable 0 s)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 s), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id]
    simp only [sub_zero, smul_eq_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    field_simp
    <;> ring
  have hdv : volume D = ENNReal.ofReal ((24 / 25) * r ^ 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ 0 - -3 * r / 5)]
    congr 1
    ring
  refine ⟨u, hu, ?_⟩
  have himg := (harea (T ∪ D)).2
  change μHE[2] (f '' (T ∪ D)) = volume (T ∪ D) at himg
  rw [measure_union hdj hDm, htv, hdv, ← ENNReal.ofReal_add (mul_nonneg hr.le hs.le) (by positivity)] at himg
  rw [← himg]
  apply measure_mono
  intro z hz
  exact ⟨by
    rw [image_union] at hz
    exact hz.elim (fun h => hT h) (fun h => hD h), (harea (T ∪ D)).1 hz⟩

end Three

section Cylindrical

private def circleDir (θ : ℝ) : ℂ := (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I

private theorem circleDir_norm (θ : ℝ) : ‖circleDir θ‖ = 1 :=
  by simpa [circleDir] using Complex.norm_cos_add_sin_mul_I θ

/-- Bound volume by integrating the areas of planes through the cylinder axis in polar coordinates. -/
private theorem cylinder_volume_bound {D : Set (ℂ × ℝ)} (hD : MeasurableSet D)
    {L : ℝ} (hL : 0 ≤ L) {C : ℝ≥0∞}
    (hradius : ∀ p ∈ D, ‖p.1‖ ≤ L)
    (hplane : ∀ θ : ℝ, volume ((fun p : ℝ × ℝ => (p.1 • circleDir θ, p.2)) ⁻¹' D) ≤ C) :
    volume D ≤ ENNReal.ofReal (Real.pi * L) * C := by
  let g : ℂ → ℝ≥0∞ := fun z => volume ((fun h : ℝ => (z,h)) ⁻¹' D)
  have hg : Measurable g := measurable_measure_prodMk_left hD
  let G : ℂ → ℝ≥0∞ := fun z => g z + g (-z)
  have hG : Measurable G := hg.add (hg.comp measurable_neg)
  have hvol : volume D = ∫⁻ z, g z := by rw [Measure.volume_eq_prod, Measure.prod_apply hD]
  have hpair : ∫⁻ z, G z = 2 * volume D := by
    change (∫⁻ z, g z + g (-z)) = _
    rw [lintegral_add_left hg, (measurePreserving_neg (volume : Measure ℂ)).lintegral_comp hg,
      ← hvol, two_mul]
  have hzero {z : ℂ} (hz : L < ‖z‖) : G z = 0 := by
    have he (w : ℂ) (hw : L < ‖w‖) : g w = 0 := by
      have he' : (fun h : ℝ => (w,h)) ⁻¹' D = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun h hh => hw.not_ge (hradius (w,h) hh)
      simp [g, he']
    change g z + g (-z) = 0
    rw [he z hz, he (-z) (by simpa using hz), add_zero]
  have hmeas : Measurable (fun p : ℝ × ℝ => G (p.1 • circleDir p.2)) := by
    apply hG.comp
    unfold circleDir
    fun_prop
  have hsections (θ : ℝ) : (∫⁻ r in Ioi (0 : ℝ), G (r • circleDir θ)) ≤ C := by
    let f : ℝ → ℝ≥0∞ := fun r => g (r • circleDir θ)
    have hf : Measurable f := hg.comp (by fun_prop)
    have hneg : (∫⁻ r in Ioi (0 : ℝ), f (-r)) = ∫⁻ r in Iio (0 : ℝ), f r := by
      have h := (measurePreserving_neg (volume : Measure ℝ)).restrict_preimage (s := Iio 0)
        measurableSet_Iio
      have hp : (fun r : ℝ => -r) ⁻¹' Iio 0 = Ioi 0 := by ext r; simp
      rw [hp] at h
      exact h.lintegral_comp hf
    calc
      _ = (∫⁻ r in Ioi (0 : ℝ), f r) + ∫⁻ r in Iio (0 : ℝ), f r := by
        simp only [G, f, neg_smul] at hneg ⊢
        exact (lintegral_add_left hf _).trans (congrArg (_ + ·) hneg)
      _ ≤ (∫⁻ r in Ici (0 : ℝ), f r) + ∫⁻ r in Iio (0 : ℝ), f r := by
        gcongr
        exact Ioi_subset_Ici_self
      _ = ∫⁻ r, f r := by simpa using lintegral_add_compl f (measurableSet_Ici (a := (0 : ℝ)))
      _ ≤ C := by
        have hs : MeasurableSet ((fun p : ℝ × ℝ => (p.1 • circleDir θ, p.2)) ⁻¹' D) :=
          hD.preimage (by fun_prop)
        have h := hplane θ
        rw [Measure.volume_eq_prod, Measure.prod_apply hs] at h
        exact h
  have hbound : 2 * volume D ≤ ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal L * C) := by
    rw [← hpair, ← Complex.lintegral_comp_polarCoord_symm G]
    have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
    rw [htarget]
    have he (p : ℝ × ℝ) : Complex.polarCoord.symm p = p.1 • circleDir p.2 := by
      simp [circleDir, Complex.real_smul, mul_add]
    simp_rw [he, smul_eq_mul]
    have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * G (p.1 • circleDir p.2)) :=
      measurable_fst.ennreal_ofReal.mul hmeas
    rw [Measure.volume_eq_prod, setLIntegral_prod_symm _ hm.aemeasurable]
    calc
      _ ≤ ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal L * C := by
        apply lintegral_mono
        intro θ
        calc
          _ ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal L * G (r • circleDir θ) := by
            apply lintegral_mono
            intro r
            change ENNReal.ofReal r * G (r • circleDir θ) ≤ ENNReal.ofReal L * G (r • circleDir θ)
            by_cases hr : r ≤ L
            · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hr) _
            · have hh : L < ‖r • circleDir θ‖ := by
                rw [norm_smul, circleDir_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg (hL.trans (le_of_lt (lt_of_not_ge hr)))]
                exact lt_of_not_ge hr
              rw [hzero hh, mul_zero, mul_zero]
          _ ≤ _ := by
            have hmθ : Measurable (fun r : ℝ => G (r • circleDir θ)) := hG.comp (by fun_prop)
            rw [lintegral_const_mul _ hmθ]
            exact mul_le_mul_right (hsections θ) _
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
        exact mul_comm _ _
  have he : ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal L * C) =
      2 * (ENNReal.ofReal (Real.pi * L) * C) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul Real.pi_pos.le]
    simp [mul_assoc]
  rw [he] at hbound
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by simp)).mp hbound

end Cylindrical

private theorem volume_exterior_bound {K : Set (E 3)} (hK : MeasurableSet K)
    {r L : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L) (hb : closedBall 0 r ⊆ K) (houter : K ⊆ closedBall 0 L)
    {M : ℝ} (hcap : ∀ u : E 3, ‖u‖ = 1 → μHE[2] (slice K u 0) ≤ ENNReal.ofReal M) :
    volume (K \ closedBall 0 r) ≤ ENNReal.ofReal (Real.pi * L * (M - Real.pi * r ^ 2)) := by
  let B := closedBall (0 : E 3) r
  let A := K \ B
  have hA : MeasurableSet A := hK.diff measurableSet_closedBall
  have hrank : finrank ℝ (WithLp 2 (ℂ × ℝ)) = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℂ × ℝ)).finrank_eq, Module.finrank_prod,
      Complex.finrank_real_complex, Module.finrank_self]
  let e : WithLp 2 (ℂ × ℝ) ≃ₗᵢ[ℝ] E 3 := (euclideanChart hrank).symm
  let F : (ℂ × ℝ) ≃ᵐ E 3 := (MeasurableEquiv.toLp 2 _).trans e.toMeasurableEquiv
  have hF : MeasurePreserving F :=
    e.measurePreserving.comp (WithLp.volume_preserving_toLp ℂ ℝ)
  have heq : volume (F ⁻¹' A) = volume A := hF.measure_preimage_equiv A
  rw [← heq, ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi * L)]
  apply cylinder_volume_bound (hA.preimage F.measurable) hL
  · intro p hp
    have hh := houter (show F p ∈ K from hp.1)
    rw [mem_closedBall, dist_zero_right] at hh
    change ‖e (WithLp.toLp 2 p)‖ ≤ L at hh
    rw [e.norm_map] at hh
    apply (sq_le_sq₀ (norm_nonneg _) hL).mp
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hh 2
    rw [WithLp.prod_norm_sq_eq_of_L2] at hsq
    change ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ L ^ 2 at hsq
    nlinarith only [hsq, sq_nonneg ‖p.2‖]
  · intro θ
    let v := F (circleDir θ, 0)
    let w := F (0, 1)
    have hv : ‖v‖ = 1 := by
      change ‖e (WithLp.toLp 2 (circleDir θ, (0 : ℝ)))‖ = 1
      rw [e.norm_map, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1), WithLp.prod_norm_sq_eq_of_L2]
      simp [circleDir_norm]
    have hw : ‖w‖ = 1 := by
      change ‖e (WithLp.toLp 2 ((0 : ℂ), (1 : ℝ)))‖ = 1
      rw [e.norm_map, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1), WithLp.prod_norm_sq_eq_of_L2]
      simp
    have hvw : ⟪v, w⟫_ℝ = 0 := by
      change ⟪e (WithLp.toLp 2 (circleDir θ, (0 : ℝ))), e (WithLp.toLp 2 ((0 : ℂ), (1 : ℝ)))⟫_ℝ = 0
      rw [e.inner_map_map, WithLp.prod_inner_apply]
      simp
    obtain ⟨u, hu, ha⟩ := pair_area hv hw hvw
    let T := (fun p : ℝ × ℝ => (p.1 • circleDir θ, p.2)) ⁻¹' (F ⁻¹' A)
    have he (p : ℝ × ℝ) : p.1 • v + p.2 • w = F (p.1 • circleDir θ, p.2) := by
      change p.1 • e (WithLp.toLp 2 (circleDir θ, (0 : ℝ))) + p.2 • e (WithLp.toLp 2 ((0 : ℂ), (1 : ℝ))) = _
      rw [← map_smul, ← map_smul, ← map_add]
      change e _ = e (WithLp.toLp 2 (p.1 • circleDir θ, p.2))
      apply congrArg e
      apply WithLp.ofLp_injective 2
      simp
    have hm : volume T ≤ μHE[2] (slice A u 0) := by
      rw [← (ha T).2]
      apply measure_mono
      rintro x ⟨p, hp, rfl⟩
      refine ⟨?_, (ha T).1 (mem_image_of_mem _ hp)⟩
      change p.1 • v + p.2 • w ∈ A
      rw [he]
      exact hp
    refine hm.trans ?_
    have hbvol : μHE[2] (slice B u 0) = ENNReal.ofReal (Real.pi * r ^ 2) := by
      simpa [B, omega_two] using slice_closedBall hu (0 : E 3) hr
    have hs : slice A u 0 = slice K u 0 \ slice B u 0 := by
      ext x
      simp [A, slice]
      tauto
    have hbsub : slice B u 0 ⊆ slice K u 0 := fun _ h => ⟨hb h.1, h.2⟩
    have hbmeas : MeasurableSet (slice B u 0) :=
      measurableSet_closedBall.inter (measurableSet_eq_fun (by fun_prop) measurable_const)
    rw [hs, measure_sdiff hbsub hbmeas.nullMeasurableSet (by simp [hbvol]), hbvol]
    exact (tsub_le_tsub_right (hcap u hu) _).trans_eq (ENNReal.ofReal_sub _ (by positivity)).symm

private theorem volume_three_contradiction {K : Set (E 3)} (hc : IsCompact K) (hK : Convex ℝ K)
    (hvol : volume K = ENNReal.ofReal (omega 3))
    (hcap : ∀ u : E 3, ‖u‖ = 1 → ∀ t, μHE[2] (slice K u t) ≤ ENNReal.ofReal (Real.pi ^ 2 / 4)) :
    False := by
  let r : ℝ := 27 / 32
  let L : ℝ := 13 / 6
  let M : ℝ := Real.pi ^ 2 / 4
  have hr : 0 < r := by norm_num [r]
  have hL : 0 ≤ L := by norm_num [L]
  have hM : 0 < M := by dsimp [M]; positivity
  have hv : (volume K).toReal = omega 3 := by rw [hvol, ENNReal.toReal_ofReal (omega_pos 3).le]
  obtain ⟨c, hcball⟩ := centroid_ball hc hK hM (hv ▸ omega_pos 3) (by simpa using hcap)
  have hradius : r ≤ (volume K).toReal / M / 2 := by
    rw [hv, omega_three]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply (le_div_iff₀ hM).mpr
    dsimp [r, M]
    have hp := Real.pi_pos
    have hs := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le hp.le
    nlinarith only [hp, hs]
  let f : E 3 ≃ᵐ E 3 := MeasurableEquiv.addLeft (-c)
  let K' := f '' K
  have hf : Isometry f := isometry_add_left (-c)
  have hv' : volume K' = ENNReal.ofReal (omega 3) := by
    have he : f '' K = f.symm ⁻¹' K := f.toEquiv.image_eq_preimage_symm K
    have hf' : MeasurePreserving f.symm := by
      change MeasurePreserving (fun x => -(-c) + x) volume volume
      simpa only [neg_neg] using measurePreserving_add_left volume c
    change volume (f '' K) = _
    rw [he, hf'.measure_preimage_equiv, hvol]
  have hball : closedBall 0 r ⊆ K' := by
    intro x hx
    refine ⟨c + x, hcball ?_, by change -c + (c + x) = x; abel⟩
    rw [mem_closedBall, dist_eq_norm]
    rw [show c + x - c = x by abel]
    exact (show ‖x‖ ≤ r by simpa [mem_closedBall] using hx).trans hradius
  have hconv : Convex ℝ K' := by
    exact hK.affine_image (AffineMap.const ℝ (E 3) (-c) + AffineMap.id ℝ (E 3))
  have hc' : IsCompact K' := hc.image hf.continuous
  have hcentral (u : E 3) (hu : ‖u‖ = 1) : μHE[2] (slice K' u 0) ≤ ENNReal.ofReal M := by
    have he : f '' slice K u ⟪u, c⟫_ℝ = slice K' u 0 := by
      ext x
      constructor
      · rintro ⟨y, ⟨hy, hyt⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, by
          change ⟪u, -c + y⟫_ℝ = 0
          change ⟪u, y⟫_ℝ = ⟪u, c⟫_ℝ at hyt
          simp [inner_add_right, hyt]⟩
      · rintro ⟨⟨y, hy, rfl⟩, hyt⟩
        refine ⟨y, ⟨hy, ?_⟩, rfl⟩
        change ⟪u, -c + y⟫_ℝ = 0 at hyt
        change ⟪u, y⟫_ℝ = ⟪u, c⟫_ℝ
        rw [inner_add_right, inner_neg_right] at hyt
        linarith
    rw [← he, hf.euclideanHausdorffMeasure_image]
    exact hcap u hu _
  have hp := Real.pi_pos
  have hp2 := pow_le_pow_left₀ hp.le Real.pi_lt_d2.le 2
  have hout : K' ⊆ closedBall 0 L := by
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    by_contra! h
    have hx0 : x ≠ 0 := by intro hx0; rw [hx0, norm_zero] at h; exact h.not_ge hL
    obtain ⟨u, hu, hlow⟩ := triangle_rectangle_area hconv hr hball hx hx0
    have hh := ENNReal.ofReal_le_ofReal_iff hM.le |>.mp (hlow.trans (hcentral u hu))
    have hmul := mul_lt_mul_of_pos_left h hr
    dsimp [M, r, L] at hh hmul
    nlinarith only [hh, hmul, hp2]
  have hdiff : Real.pi * r ^ 2 ≤ M := by
    dsimp [M, r]
    have ht := mul_le_mul_of_nonneg_right Real.pi_gt_d2.le hp.le
    nlinarith only [ht, hp]
  obtain hexterior := volume_exterior_bound hc'.isClosed.measurableSet hr.le hL hball hout hcentral
  rw [measure_sdiff hball measurableSet_closedBall.nullMeasurableSet (isCompact_closedBall _ _).measure_lt_top.ne,
    hv', volume_ball_scale 3 0 hr.le, ← ENNReal.ofReal_sub _ (mul_nonneg (omega_pos 3).le (pow_nonneg hr.le _))] at hexterior
  have hs : 0 ≤ Real.pi * L * (M - Real.pi * r ^ 2) := mul_nonneg (mul_nonneg hp.le hL) (sub_nonneg.mpr hdiff)
  have hh := (ENNReal.ofReal_le_ofReal_iff hs).mp hexterior
  rw [omega_three] at hh
  have hh' : (4 / 3 : ℝ) * (1 - r ^ 3) ≤ L * (M - Real.pi * r ^ 2) := by
    apply (mul_le_mul_iff_right₀ hp).mp
    calc
      _ = 4 * Real.pi / 3 - 4 * Real.pi / 3 * r ^ 3 := by ring
      _ ≤ Real.pi * L * (M - Real.pi * r ^ 2) := hh
      _ = _ := by ring
  dsimp [L, M, r] at hh'
  nlinarith only [hh', hp2, Real.pi_gt_d2]

private theorem normalized_contradiction {n : ℕ} (hn : 2 ≤ n) {K : Set (E n)}
    (hc : IsCompact K) (hK : Convex ℝ K) (hvol : volume K = ENNReal.ofReal (omega n))
    {m : ℝ} (hm : 0 ≤ m) (hm' : m < omega (n - 1))
    (hcap : ∀ v : E n, ‖v‖ = 1 → ∀ t, sec K v t ≤ m) : False := by
  have : NeZero n := ⟨by omega⟩
  have hv : (volume K).toReal = omega n := by rw [hvol, ENNReal.toReal_ofReal (omega_pos n).le]
  by_cases hn2 : n = 2
  · subst n
    have hl := volume_two_le_of_slices hc hK hm hcap
    rw [hvol] at hl
    have h := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (omega_pos 2).le (sq_nonneg _))).mp hl
    have hlt : (m / 2) ^ 2 < 1 := by
      rw [show (1 : ℝ) = 1 ^ 2 by norm_num]
      apply pow_lt_pow_left₀ _ (by positivity) (by decide : (2 : ℕ) ≠ 0)
      rw [show (2 : ℕ) - 1 = 1 by decide, omega_one] at hm'
      linarith
    nlinarith only [h, mul_lt_mul_of_pos_left hlt (omega_pos 2)]
  by_cases hn3 : n = 3
  · subst n
    apply volume_three_contradiction hc hK hvol
    intro v h t
    refine (slice_norm_bound hn hc h t (hcap v h t)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_left hm'.le (ballFraction_pos (3 - 1)).le
    change ballFraction 2 * m ≤ _
    change ballFraction 2 * m ≤ ballFraction 2 * omega 2 at hh
    unfold ballFraction at hh ⊢
    rw [omega_two] at hh ⊢
    nlinarith only [hh]
  let β := ballFraction (n - 1)
  let M := β * ((m + omega (n - 1)) / 2)
  have hM : 0 < M := mul_pos (ballFraction_pos _) (by linarith [omega_pos (n - 1)])
  have hM' : M < β * omega (n - 1) := mul_lt_mul_of_pos_left (by linarith) (ballFraction_pos _)
  obtain ⟨c, hsub⟩ := centroid_ball hc hK hM (by rw [hv]; exact omega_pos n) (by
    intro v hvv t
    rw [finrank_euclideanSpace_fin]
    refine (slice_norm_bound hn hc hvv t (hcap v hvv t)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) (ballFraction_pos _).le)
  have hr : 1 < (volume K).toReal / M / 2 := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply (lt_div_iff₀ hM).mpr
    rw [hv]
    have hb := ballFraction_large n (by omega)
    have hscale : 2 * (β * omega (n - 1)) ≤ omega n := by
      calc
        _ = β ^ 2 * ((2 : ℝ) ^ (n - 1) * 2) := by
          dsimp [β, ballFraction]
          field_simp
        _ = β ^ 2 * (2 : ℝ) ^ n := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
        _ ≤ ballFraction n * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hb (by positivity)
        _ = omega n := by unfold ballFraction; field_simp
    simpa only [one_mul] using (mul_lt_mul_of_pos_left hM' (show (0 : ℝ) < 2 by norm_num)).trans_le hscale
  have hmBall := measure_mono (μ := (volume : Measure (E n))) hsub
  rw [volume_ball_scale _ _ (by linarith : 0 ≤ (volume K).toReal / M / 2), hvol] at hmBall
  rw [ENNReal.toReal_ofReal (omega_pos n).le] at hmBall
  have h := (ENNReal.ofReal_le_ofReal_iff (omega_pos n).le).mp hmBall
  have hpow : 1 < ((volume K).toReal / M / 2) ^ n := by
    simpa using pow_lt_pow_left₀ hr (by norm_num : (0 : ℝ) ≤ 1) (by omega : n ≠ 0)
  rw [hv] at hpow
  nlinarith only [h, mul_lt_mul_of_pos_left hpow (omega_pos n)]

private theorem er_power {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) :
    (er m x) ^ m = x / omega m := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold er
  rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hx (omega_pos _).le)]
  simp [hm']

private theorem sec_scale {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) (K : Set (E n))
    (v : E n) (t : ℝ) : sec (a • K) v t = a ^ (n - 1) * sec K v (t / a) := by
  have he : slice (a • K) v t = a • slice K v (t / a) := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, ht⟩
      refine ⟨y, ⟨hy, ?_⟩, rfl⟩
      change ⟪v, a • y⟫_ℝ = t at ht
      rw [real_inner_smul_right] at ht
      exact (eq_div_iff ha.ne').mpr (by linarith)
    · rintro ⟨y, ⟨hy, ht⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, ?_⟩
      change ⟪v, y⟫_ℝ = t / a at ht
      change ⟪v, a • y⟫_ℝ = t
      rw [real_inner_smul_right, ht]
      field_simp
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  change (μH[(n : ℝ) - 1] (slice (a • K) v t)).toReal =
    a ^ (n - 1) * (μH[(n : ℝ) - 1] (slice K v (t / a))).toReal
  rw [he, ← hcast, hausdorffMeasure_smul₀ (by positivity) ha.ne', NNReal.rpow_natCast, ENNReal.toReal_smul]
  simp [NNReal.smul_def, Real.norm_eq_abs, abs_of_pos ha]

end
end OMA

open OMA OMA.S_mo_358940

/-- The largest section in diameter-based Hausdorff measure bounds the effective radius. -/
theorem OMA.solution : type_of% @OMA.S_mo_358940.main := by
  intro n A hn hc hA hne u t hu hmax
  have hV : 0 < (volume A).toReal := by
    refine ENNReal.toReal_pos ?_ hc.measure_lt_top.ne
    exact ((isOpen_interior.measure_pos volume hne).trans_le (measure_mono interior_subset)).ne'
  let R := er n (volume A).toReal
  have hR : 0 < R := Real.rpow_pos_of_pos (div_pos hV (omega_pos n)) _
  have hRp : R ^ n = (volume A).toReal / omega n := er_power (by omega) hV.le
  by_contra! hfail
  have hbase : 0 ≤ sec A u t / omega (n - 1) := div_nonneg ENNReal.toReal_nonneg (omega_pos _).le
  have hp := pow_lt_pow_left₀ hfail (Real.rpow_nonneg hbase _) (by omega : n - 1 ≠ 0)
  change (er (n - 1) (sec A u t)) ^ (n - 1) < R ^ (n - 1) at hp
  rw [er_power (m := n - 1) (x := sec A u t) (by omega)
    (show 0 ≤ sec A u t from ENNReal.toReal_nonneg)] at hp
  let a := R⁻¹
  have ha : 0 < a := inv_pos.mpr hR
  let K := a • A
  have hKvol : volume K = ENNReal.ofReal (omega n) := by
    change volume (a • A) = _
    rw [Measure.addHaar_smul_of_nonneg _ ha.le, finrank_euclideanSpace_fin,
      ← ENNReal.ofReal_toReal hc.measure_lt_top.ne, ← ENNReal.ofReal_mul (by positivity : 0 ≤ a ^ n)]
    congr 1
    have he := (eq_div_iff (omega_pos n).ne').mp hRp
    dsimp [a]
    rw [inv_pow, ← he, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hR.ne'), one_mul]
  let m := a ^ (n - 1) * sec A u t
  have hm : 0 ≤ m := mul_nonneg (pow_nonneg ha.le _) ENNReal.toReal_nonneg
  have hm' : m < omega (n - 1) := by
    have hl := (div_lt_iff₀ (omega_pos (n - 1))).mp hp
    have hh := mul_lt_mul_of_pos_left hl (pow_pos ha (n - 1))
    dsimp [a] at hh
    rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hR.ne'), one_mul] at hh
    simpa only [m, a, inv_pow] using hh
  refine normalized_contradiction hn (hc.smul a) (hA.smul a) hKvol hm hm' ?_
  intro v hv s
  rw [sec_scale hn ha]
  exact mul_le_mul_of_nonneg_left (hmax v (s / a) hv) (pow_nonneg ha.le _)

