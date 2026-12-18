import OMAStatements.S_mo_330051
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.MetricSpace.Contracting

/-
Crux. For every n : ℕ with 0 < n and every M : Type equipped with a Hausdorff
topology, a ChartedSpace (EuclideanSpace ℝ (Fin n)) M, an IsManifold (𝓡 n) ∞ M
structure, a CompactSpace M instance and a Nonempty M instance, there are m : ℕ,
a simplicial complex K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m)) with
K.faces.Finite, and a homeomorphism f : K.space ≃ₜ M such that for every
s ∈ K.faces and every p : K.space with p.val ∈ convexHull ℝ (s : Set _), there
exists F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) with
ContDiffAt ℝ 1 F p.val and Function.Injective ((fderiv ℝ F p.val).comp
(affineSpan ℝ (s : Set _)).direction.subtypeL), and such that for every q in
the filter 𝓝 p, q.val ∈ convexHull ℝ (s : Set _) implies
extChartAt (𝓡 n) (f p) (f q) = F q.val.
This is the smooth triangulation step in Bowditch, Bilipschitz triangulations,
Sections 6 and 7.
-/

open Bundle Geometry Set Filter Manifold MeasureTheory
open scoped BigOperators ContDiff ENNReal Manifold NNReal Topology

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    {M N : Type*} [EMetricSpace M] [EMetricSpace N] [ChartedSpace H M] [ChartedSpace H' N]
    [IsManifold I 1 M] [IsManifold J 1 N]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [RiemannianBundle (fun x : N ↦ TangentSpace J x)]
    [IsRiemannianManifold I M] [IsRiemannianManifold J N]

private theorem lipschitzOnWith_of_mfderiv_bound {g : M → N} {x : M}
    {C : ℝ≥0} (hC : 0 < C)
    (h : ∀ᶠ y in 𝓝 x, ContMDiffAt I J 1 g y ∧
      ∀ v : TangentSpace I y, ‖mfderiv I J g y v‖ₑ ≤ (C : ℝ≥0∞) * ‖v‖ₑ) :
    ∃ s ∈ 𝓝 x, LipschitzOnWith C g s := by
  obtain ⟨ε, hε, hball⟩ := EMetric.mem_nhds_iff.mp h
  let r := ε / 2
  have hr : 0 < r := ENNReal.div_pos hε.ne' (by norm_num)
  refine ⟨Metric.eball x (r / 2), Metric.eball_mem_nhds _ (ENNReal.div_pos hr.ne' (by norm_num)),
    fun a ha b hb => ?_⟩
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  have hdiv {u v : ℝ≥0∞} : u < v / (C : ℝ≥0∞) ↔ (C : ℝ≥0∞) * u < v := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hC0) (Or.inl ENNReal.coe_ne_top), mul_comm u]
  by_contra! hbad
  have hab : edist a b < r := by
    apply (edist_triangle a x b).trans_lt
    rw [← ENNReal.add_halves r, edist_comm x b]
    exact ENNReal.add_lt_add ha hb
  have hdist : riemannianEDist I a b < min r (edist (g a) (g b) / C) := by
    rw [← IsRiemannianManifold.out (I := I)]
    exact lt_min hab (hdiv.mpr hbad)
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hdist
  have hshort := hlen.trans_le (min_le_left _ _)
  have hinside : MapsTo γ (Icc 0 1) (Metric.eball x ε) := by
    intro t ht
    have hta : edist (γ t) a ≤ pathELength I γ 0 t := by
      rw [edist_comm, IsRiemannianManifold.out (I := I)]
      exact riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_right ht.2))
        hγ0 rfl ht.1
    have hta' := hta.trans (pathELength_mono le_rfl ht.2)
    apply (edist_triangle (γ t) a x).trans_lt
    rw [← ENNReal.add_halves ε]
    exact ENNReal.add_lt_add (hta'.trans_lt hshort) ((show edist a x < r / 2 from ha).trans_le
      ENNReal.half_le_self)
  have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) J 1 (g ∘ γ) (Icc 0 1) := by
    intro t ht
    exact (hball (hinside ht)).1.comp_contMDiffWithinAt t (hγ t ht)
  have htarget : edist (g a) (g b) ≤ pathELength J (g ∘ γ) 0 1 := by
    rw [IsRiemannianManifold.out (I := J)]
    exact riemannianEDist_le_pathELength hcomp (congrArg g hγ0) (congrArg g hγ1) zero_le_one
  have hbound : pathELength J (g ∘ γ) 0 1 ≤ (C : ℝ≥0∞) * pathELength I γ 0 1 := by
    rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo,
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    apply setLIntegral_mono' measurableSet_Ioo
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hg := hball (hinside ht')
    have hγt := (hγ t ht').contMDiffAt (Icc_mem_nhds ht.1 ht.2)
    rw [mfderiv_comp _ (hg.1.mdifferentiableAt one_ne_zero) (hγt.mdifferentiableAt one_ne_zero),
      ContinuousLinearMap.comp_apply]
    exact hg.2 _
  exact (hdiv.mp (hlen.trans_le (min_le_right _ _))).not_ge (htarget.trans hbound)

end

section

variable {n : ℕ} {M : Type*} [EMetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M]

private theorem extChartAt_lipschitz_nhds (x : M) :
    ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x, LipschitzOnWith C (extChartAt (𝓡 n) x) s := by
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x) := by
    obtain ⟨g, hg, hg'⟩ := IsContMDiffRiemannianBundle.exists_contMDiff
      (IB := 𝓡 n) (n := ∞) (F := EuclideanSpace ℝ (Fin n))
      (E := fun x : M ↦ TangentSpace (𝓡 n) x)
    exact ⟨g, hg.continuous, hg'⟩
  obtain ⟨C, hC, hbound⟩ := eventually_enorm_mfderiv_extChartAt_lt (𝓡 n) x
  refine ⟨C, lipschitzOnWith_of_mfderiv_bound (I := 𝓡 n) (J := 𝓡 n) hC ?_⟩
  filter_upwards [hbound, chart_source_mem_nhds (EuclideanSpace ℝ (Fin n)) x] with y hy hs
  refine ⟨contMDiffAt_extChartAt' hs, fun v => ?_⟩
  rw [enorm_tangentSpace_vectorSpace]
  letI (z : EuclideanSpace ℝ (Fin n)) := normedAddCommGroupTangentSpaceVectorSpace z
  letI (z : EuclideanSpace ℝ (Fin n)) := normedSpaceTangentSpaceVectorSpace z
  exact (ContinuousLinearMap.le_opENorm (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x) y) v).trans
    (mul_le_mul_of_nonneg_right hy.le zero_le)

private theorem extChartAt_symm_lipschitz_nhds (x : M) :
    ∃ C : ℝ≥0, ∃ s ∈ 𝓝 (extChartAt (𝓡 n) x x),
      LipschitzOnWith C (extChartAt (𝓡 n) x).symm s := by
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x) := by
    obtain ⟨g, hg, hg'⟩ := IsContMDiffRiemannianBundle.exists_contMDiff
      (IB := 𝓡 n) (n := ∞) (F := EuclideanSpace ℝ (Fin n))
      (E := fun x : M ↦ TangentSpace (𝓡 n) x)
    exact ⟨g, hg.continuous, hg'⟩
  obtain ⟨C, hC, hbound⟩ := eventually_enorm_mfderivWithin_symm_extChartAt_lt (𝓡 n) x
  rw [(𝓡 n).range_eq_univ, nhdsWithin_univ] at hbound
  have ht := extChartAt_target_mem_nhdsWithin (I := 𝓡 n) x
  rw [(𝓡 n).range_eq_univ, nhdsWithin_univ] at ht
  refine ⟨C, lipschitzOnWith_of_mfderiv_bound (I := 𝓡 n) (J := 𝓡 n) hC ?_⟩
  filter_upwards [hbound, ht] with y hy hs
  have hsm := contMDiffWithinAt_extChartAt_symm_range (n := 1) (I := 𝓡 n) x hs
  rw [(𝓡 n).range_eq_univ, contMDiffWithinAt_univ] at hsm
  refine ⟨hsm, fun v => ?_⟩
  rw [enorm_tangentSpace_vectorSpace (x := y) (v := v)]
  letI (z : EuclideanSpace ℝ (Fin n)) := normedAddCommGroupTangentSpaceVectorSpace z
  letI (z : EuclideanSpace ℝ (Fin n)) := normedSpaceTangentSpaceVectorSpace z
  rw [mfderivWithin_univ] at hy
  exact (ContinuousLinearMap.le_opENorm (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm y) v).trans
    (mul_le_mul_of_nonneg_right hy.le zero_le)

end

private theorem exists_affine_interpolation {d e : ℕ}
    (s : Finset (EuclideanSpace ℝ (Fin d)))
    (hs : AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin e)) :
    ∃ F : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin e),
      EqOn F u (s : Set _) := by
  classical
  obtain ⟨t, hst, ht, hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  let b : AffineBasis t ℝ (EuclideanSpace ℝ (Fin d)) := ⟨(↑), ht, by rwa [Subtype.range_coe]⟩
  let F : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin e) :=
    ∑ i : s, ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (u i)).toAffineMap.comp
      (b.coord ⟨i, hst i.property⟩)
  refine ⟨F, fun x hx => ?_⟩
  let j : s := ⟨x, hx⟩
  change F j.val = u j.val
  let ev : (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin e)) →+
      EuclideanSpace ℝ (Fin e) :=
    { toFun := fun A => A j
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev F = u j.val
  dsimp only [F]
  rw [map_sum, Finset.sum_eq_single j]
  · change (b.coord ⟨j, hst j.property⟩ (b ⟨j, hst j.property⟩)) • u j.val = _
    rw [b.coord_apply_eq, one_smul]
  · intro i hi hij
    have htij : (⟨i.val, hst i.property⟩ : t) ≠ ⟨j.val, hst j.property⟩ :=
      fun he => hij (Subtype.ext (congrArg (fun z : t => z.val) he))
    change (b.coord ⟨i, hst i.property⟩ (b ⟨j, hst j.property⟩)) • u i.val = 0
    rw [b.coord_apply_ne htij, zero_smul]
  · simp

private theorem exists_ambient_piecewise_affine {d e : ℕ}
    (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))) (hK : K.faces.Finite)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin e)) :
    ∃ (f : K.space → EuclideanSpace ℝ (Fin e)), Continuous f ∧
      ∀ s ∈ K.faces, ∃ F : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin e),
        EqOn F u (s : Set _) ∧ ∀ p : K.space, p.val ∈ convexHull ℝ (s : Set _) → f p = F p.val := by
  classical
  letI : Fintype K.faces := hK.fintype
  choose F hF using fun s : K.faces => exists_affine_interpolation s.val (K.indep s.property) u
  let face (p : K.space) : K.faces := ⟨(SimplicialComplex.mem_space_iff.mp p.property).choose,
    (SimplicialComplex.mem_space_iff.mp p.property).choose_spec.1⟩
  have hface (p : K.space) : p.val ∈ convexHull ℝ ((face p).val : Set _) :=
    (SimplicialComplex.mem_space_iff.mp p.property).choose_spec.2
  let f (p : K.space) := F (face p) p.val
  have hagree (s : K.faces) (p : K.space) (hp : p.val ∈ convexHull ℝ (s.val : Set _)) :
      f p = F s p.val := by
    have hp' : p.val ∈ convexHull ℝ (((face p).val ∩ s.val : Finset _) : Set _) :=
      by simpa only [Finset.coe_inter] using K.inter_subset_convexHull (face p).property s.property ⟨hface p, hp⟩
    apply AffineMap.eqOn_affineSpan (s := (((face p).val ∩ s.val : Finset _) : Set _)) _
      (convexHull_subset_affineSpan _ hp')
    intro v hv
    have hv' := Finset.mem_inter.mp (Finset.mem_coe.mp hv)
    exact (hF (face p) hv'.1).trans (hF s hv'.2).symm
  refine ⟨f, ?_, fun s hs => ⟨F ⟨s, hs⟩, hF ⟨s, hs⟩, hagree ⟨s, hs⟩⟩⟩
  let S (s : K.faces) : Set K.space := Subtype.val ⁻¹' convexHull ℝ (s.val : Set _)
  have hcover : ⋃ i, S i = univ := by
    ext p
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨face p, hface p⟩
  apply (locallyFinite_of_finite S).continuous hcover
  · exact fun s => (s.val.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage continuous_subtype_val
  · intro s
    apply ((F s).continuous_of_finiteDimensional.comp continuous_subtype_val).continuousOn.congr
    exact fun p hp => hagree s p hp

private theorem exists_piecewise_affine {d e : ℕ}
    (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))) (hK : K.faces.Finite)
    (L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin e)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin e))
    (hu : ∀ s ∈ K.faces, ∃ t ∈ L.faces, u '' (s : Set _) = (t : Set _)) :
    ∃ (f : K.space → L.space), Continuous f ∧
      ∀ s ∈ K.faces, ∃ F : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin e),
        EqOn F u (s : Set _) ∧ ∀ p : K.space, p.val ∈ convexHull ℝ (s : Set _) → (f p).val = F p.val := by
  obtain ⟨f, hf, hfaces⟩ := exists_ambient_piecewise_affine K hK u
  have hmap (p : K.space) : f p ∈ L.space := by
    obtain ⟨s, hs, hp⟩ := SimplicialComplex.mem_space_iff.mp p.property
    obtain ⟨t, ht, hst⟩ := hu s hs
    obtain ⟨F, hF, hpF⟩ := hfaces s hs
    have himage : F '' convexHull ℝ (s : Set _) = convexHull ℝ (t : Set _) := by
      rw [F.image_convexHull, hF.image_eq, hst]
    apply L.convexHull_subset_space ht
    rw [← himage, hpF p hp]
    exact mem_image_of_mem _ hp
  exact ⟨fun p => ⟨f p, hmap p⟩, hf.subtype_mk hmap, hfaces⟩

private theorem exists_unit_vertices (m : ℕ) :
    ∃ v : Fin m → EuclideanSpace ℝ (Fin m), LinearIndependent ℝ v ∧
      (∀ i j, i ≠ j → dist (v i) (v j) = 1) := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let v (i : Fin m) := (Real.sqrt 2)⁻¹ • b i
  refine ⟨v, ?_, fun i j hij => ?_⟩
  · exact b.toBasis.linearIndependent.units_smul (fun _ => Units.mk0 (Real.sqrt 2)⁻¹ (by positivity))
  · have horth := orthonormal_iff_ite.mp b.orthonormal i j
    rw [if_neg hij] at horth
    have hnorm : ‖b i - b j‖ = Real.sqrt 2 := by
      have hsq : ‖b i - b j‖ ^ 2 = 2 := by
        rw [norm_sub_sq_real, horth, b.orthonormal.1 i, b.orthonormal.1 j]
        norm_num
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), norm_nonneg (b i - b j),
        Real.sqrt_nonneg 2]
    simp only [v, dist_eq_norm, ← smul_sub, norm_smul, hnorm, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact inv_mul_cancel₀ (by positivity)

private theorem piecewiseAffine_leftInverse {d e : ℕ}
    {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))}
    {L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin e))}
    {f : K.space → L.space} {g : L.space → K.space}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin e)}
    {v : EuclideanSpace ℝ (Fin e) → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ s ∈ K.faces, ∃ t ∈ L.faces, u '' (s : Set _) = (t : Set _))
    (hf : ∀ s ∈ K.faces, ∃ F : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin e),
        EqOn F u (s : Set _) ∧ ∀ p : K.space, p.val ∈ convexHull ℝ (s : Set _) → (f p).val = F p.val)
    (hg : ∀ t ∈ L.faces, ∃ G : EuclideanSpace ℝ (Fin e) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
        EqOn G v (t : Set _) ∧ ∀ q : L.space, q.val ∈ convexHull ℝ (t : Set _) → (g q).val = G q.val)
    (hi : ∀ s ∈ K.faces, ∀ x ∈ s, v (u x) = x) : Function.LeftInverse g f := by
  intro p
  obtain ⟨s, hs, hp⟩ := SimplicialComplex.mem_space_iff.mp p.property
  obtain ⟨t, ht, hst⟩ := hu s hs
  obtain ⟨F, hF, hfF⟩ := hf s hs
  obtain ⟨G, hG, hgG⟩ := hg t ht
  have himage : F '' convexHull ℝ (s : Set _) = convexHull ℝ (t : Set _) := by
    rw [F.image_convexHull, hF.image_eq, hst]
  have hp' : (f p).val ∈ convexHull ℝ (t : Set _) := by
    rw [hfF p hp, ← himage]
    exact mem_image_of_mem _ hp
  apply Subtype.ext
  rw [hgG (f p) hp', hfF p hp]
  have hEq : EqOn (G.comp F) (AffineMap.id ℝ _) (s : Set _) := by
    intro x hx
    change G (F x) = x
    rw [hF hx, hG (hst ▸ mem_image_of_mem u hx)]
    exact hi s hs x hx
  exact AffineMap.eqOn_affineSpan hEq (convexHull_subset_affineSpan _ hp)

private theorem normalize_complex {d : ℕ}
    (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))) (hK : K.faces.Finite) :
    ∃ (e : ℕ) (L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin e))),
      L.faces.Finite ∧ (∀ t ∈ L.faces, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → dist a b = 1) ∧
      ∃ f : L.space ≃ₜ K.space, ∀ t ∈ L.faces, ∃ s ∈ K.faces,
        ∃ (F : EuclideanSpace ℝ (Fin e) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
          (G : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin e)),
          ∀ p : L.space, p.val ∈ convexHull ℝ (t : Set _) →
            (f p).val ∈ convexHull ℝ (s : Set _) ∧ (f p).val = F p.val ∧
            G (f p).val = p.val := by
  classical
  have hV : K.vertices.Finite := K.vertices_eq ▸ hK.biUnion (fun s _ => s.finite_toSet)
  letI : Fintype K.vertices := hV.fintype
  let e := Fintype.card K.vertices
  let index : K.vertices ≃ Fin e := Fintype.equivFin _
  obtain ⟨v, hv, hd⟩ := exists_unit_vertices e
  let u₀ : K.vertices → EuclideanSpace ℝ (Fin e) := v ∘ index
  let u (x : EuclideanSpace ℝ (Fin d)) := if hx : x ∈ K.vertices then u₀ ⟨x, hx⟩ else 0
  let w (x : EuclideanSpace ℝ (Fin e)) : EuclideanSpace ℝ (Fin d) :=
    if hx : x ∈ range v then (index.symm hx.choose).val else 0
  have hmem (s : Finset (EuclideanSpace ℝ (Fin d))) (hs : s ∈ K.faces) {x} (hx : x ∈ s) :
      x ∈ K.vertices := K.vertices_eq ▸ mem_biUnion hs hx
  have hux {x} (hx : x ∈ K.vertices) : u x = v (index ⟨x, hx⟩) := dif_pos hx
  have hwu {x} (hx : x ∈ K.vertices) : w (u x) = x := by
    have hx' : u x ∈ range v := ⟨index ⟨x, hx⟩, (hux hx).symm⟩
    have he : hx'.choose = index ⟨x, hx⟩ := hv.injective (hx'.choose_spec.trans (hux hx))
    dsimp only [w]
    rw [dif_pos hx', he, Equiv.symm_apply_apply]
  let P := K.toPreAbstractSimplicialComplex.map u
  have hP : P.faces.Finite := by
    change (Set.image (fun s : Finset (EuclideanSpace ℝ (Fin d)) => s.image u) K.faces).Finite
    exact hK.image _
  have hsub : (⋃ t ∈ P.faces, (t : Set _)) ⊆ range v := by
    intro x hx
    obtain ⟨_, ⟨s, hs, rfl⟩, hxs⟩ := mem_iUnion₂.mp hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxs
    exact ⟨index ⟨y, hmem s hs hy⟩, (hux (hmem s hs hy)).symm⟩
  let L := SimplicialComplex.ofAffineIndependent (𝕜 := ℝ) P
    (hv.affineIndependent.range.mono hsub)
  have hfin : L.faces.Finite := hP
  have hforward (s) (hs : s ∈ K.faces) :
      ∃ t ∈ L.faces, u '' (s : Set _) = (t : Set _) :=
    ⟨s.image u, ⟨s, hs, rfl⟩, Finset.coe_image.symm⟩
  have himage (s) (hs : s ∈ K.faces) : w '' (s.image u : Finset _) = (s : Set _) := by
    rw [Finset.coe_image, image_image]
    exact (show EqOn (w ∘ u) id (s : Set _) from fun x hx => hwu (hmem s hs hx)).image_eq.trans
      (image_id _)
  have hback (t) (ht : t ∈ L.faces) :
      ∃ s ∈ K.faces, w '' (t : Set _) = (s : Set _) := by
    obtain ⟨s, hs, rfl⟩ := ht
    exact ⟨s, hs, himage s hs⟩
  obtain ⟨g, hg, hg'⟩ := exists_piecewise_affine K hK L u hforward
  obtain ⟨f, hf, hf'⟩ := exists_piecewise_affine L hfin K w hback
  have hfg := piecewiseAffine_leftInverse hforward hg' hf' (fun s hs _ hx => hwu (hmem s hs hx))
  have hgf := piecewiseAffine_leftInverse hback hf' hg' (fun t ht x hx => by
    obtain ⟨s, hs, rfl⟩ := ht
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [hwu (hmem s hs hy)])
  let f₀ : L.space ≃ₜ K.space := ⟨⟨f, g, hgf, hfg⟩, hf, hg⟩
  refine ⟨e, L, hfin, ?_, f₀, ?_⟩
  · intro t ht a ha b hb hab
    obtain ⟨s, hs, rfl⟩ := ht
    obtain ⟨a', ha', hea⟩ := Finset.mem_image.mp (show a ∈ s.image u from ha)
    obtain ⟨b', hb', heb⟩ := Finset.mem_image.mp (show b ∈ s.image u from hb)
    rw [← hea, ← heb, hux (hmem s hs ha'), hux (hmem s hs hb')] at hab ⊢
    exact hd _ _ (fun h => hab (congrArg v h))
  · intro t ht
    obtain ⟨s, hs, ht'⟩ := hback t ht
    obtain ⟨F, hF, hfF⟩ := hf' t ht
    obtain ⟨G, hG, hgG⟩ := hg' s hs
    refine ⟨s, hs, F, G, fun p hp => ?_⟩
    have hp' : (f p).val ∈ convexHull ℝ (s : Set _) := by
      rw [hfF p hp, ← ht', ← hF.image_eq, ← F.image_convexHull]
      exact mem_image_of_mem _ hp
    refine ⟨hp', hfF p hp, ?_⟩
    change G (f p).val = p.val
    rw [← hgG (f p) hp', hgf p]

private theorem exists_smooth_left_inverse_on_affine {d e : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {p : EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin e)} (hF : ContDiffAt ℝ 1 F p)
    (hI : Function.Injective ((fderiv ℝ F p).comp S.subtypeL)) :
    ∃ G : EuclideanSpace ℝ (Fin e) → EuclideanSpace ℝ (Fin d),
      ContDiffAt ℝ 1 G (F p) ∧
      ∀ᶠ q in 𝓝 p, q - p ∈ S → G (F q) = q := by
  let A : S →L[ℝ] EuclideanSpace ℝ (Fin e) := (fderiv ℝ F p).comp S.subtypeL
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (f := A) hI
  let shift (z : S) := S.subtypeL z + p
  have hshift0 : shift 0 = p := by simp [shift]
  have hshift : HasFDerivAt shift S.subtypeL (0 : S) :=
    S.subtypeL.hasFDerivAt.add_const p
  have hshiftsmooth : ContDiffAt ℝ 1 shift (0 : S) :=
    S.subtypeL.contDiff.contDiffAt.add contDiffAt_const
  let ψ : S → S := L ∘ F ∘ shift
  have hFat : ContDiffAt ℝ 1 F (shift 0) := hshift0 ▸ hF
  have hψdiff : ContDiffAt ℝ 1 ψ (0 : S) :=
    L.contDiff.contDiffAt.comp 0 (hFat.comp 0 hshiftsmooth)
  have hFderiv : HasFDerivAt F (fderiv ℝ F p) (shift 0) :=
    hshift0 ▸ (hF.differentiableAt one_ne_zero).hasFDerivAt
  have hψ : HasFDerivAt ψ (L.comp A) (0 : S) :=
    L.hasFDerivAt.comp 0 (hFderiv.comp 0 hshift)
  have hId : L.comp A = ContinuousLinearMap.id ℝ S := ContinuousLinearMap.ext hL
  let ee : S ≃L[ℝ] S := ContinuousLinearEquiv.refl ℝ S
  have hψ' : HasFDerivAt ψ (ee : S →L[ℝ] S) (0 : S) := by
    have hee : (ee : S →L[ℝ] S) = ContinuousLinearMap.id ℝ S :=
      ContinuousLinearMap.ext fun _ => rfl
    simpa only [hId, hee] using hψ
  let v := hψdiff.localInverse (f' := ee) hψ' one_ne_zero
  have hv := hψdiff.to_localInverse (f' := ee) hψ' one_ne_zero
  have hvleft := (hψdiff.hasStrictFDerivAt' hψ' one_ne_zero).eventually_left_inverse
  have hvleft' : ∀ᶠ z in 𝓝 (0 : S), v (ψ z) = z := hvleft
  have h0 : ψ 0 = L (F p) := by simp [ψ, hshift0]
  have hv' : ContDiffAt ℝ 1 v (L (F p)) := h0 ▸ hv
  let G := shift ∘ v ∘ L
  have hG : ContDiffAt ℝ 1 G (F p) := by
    have hv0 : v (L (F p)) = 0 := h0 ▸ hvleft'.self_of_nhds
    have hsmooth : ContDiffAt ℝ 1 shift (v (L (F p))) := hv0 ▸ hshiftsmooth
    exact hsmooth.comp (F p) (hv'.comp (F p) L.contDiff.contDiffAt)
  refine ⟨G, hG, ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hvleft'
  filter_upwards [Metric.ball_mem_nhds p hr] with q hq hqS
  let z : S := ⟨q - p, hqS⟩
  have hz : z ∈ Metric.ball (0 : S) r := by
    simpa [Metric.mem_ball, dist_eq_norm, z] using hq
  have hleft : v (ψ z) = z := hball hz
  have hshiftz : shift z = q := by simp [shift, z]
  change shift (v (L (F q))) = q
  rw [← hshiftz]
  change shift (v (ψ z)) = shift z
  rw [hleft]

private def SmoothSimplexCharts {n m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))) (f : K.space ≃ₜ M) : Prop :=
  ∀ s ∈ K.faces, ∀ p : K.space, p.val ∈ convexHull ℝ (s : Set _) →
    ∃ (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
      (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
      ContDiffAt ℝ 1 F p.val ∧
      ContDiffAt ℝ 1 G (extChartAt (𝓡 n) (f p) (f p)) ∧
      ∀ᶠ q in 𝓝 p, q.val ∈ convexHull ℝ (s : Set _) →
        extChartAt (𝓡 n) (f p) (f q) = F q.val ∧
        G (extChartAt (𝓡 n) (f p) (f q)) = q.val

private def ImmersiveSimplexCharts {n m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))) (f : K.space ≃ₜ M) : Prop :=
  ∀ s ∈ K.faces, ∀ p : K.space, p.val ∈ convexHull ℝ (s : Set _) →
    ∃ F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n),
      ContDiffAt ℝ 1 F p.val ∧
      Function.Injective ((fderiv ℝ F p.val).comp (affineSpan ℝ (s : Set (EuclideanSpace ℝ (Fin m)))).direction.subtypeL) ∧
      ∀ᶠ q in 𝓝 p, q.val ∈ convexHull ℝ (s : Set _) →
        extChartAt (𝓡 n) (f p) (f q) = F q.val

private theorem smoothSimplexCharts_of_immersiveSimplexCharts {n m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))} {f : K.space ≃ₜ M}
    (h : ImmersiveSimplexCharts (n := n) K f) : SmoothSimplexCharts (n := n) K f := by
  intro s hs p hp
  obtain ⟨F, hF, hImm, hFchart⟩ := h s hs p hp
  let A := affineSpan ℝ (s : Set (EuclideanSpace ℝ (Fin m)))
  obtain ⟨G, hG, hGin⟩ := exists_smooth_left_inverse_on_affine A.direction hF hImm
  have hFp : extChartAt (𝓡 n) (f p) (f p) = F p.val := hFchart.self_of_nhds hp
  rw [← hFp] at hG
  refine ⟨F, G, hF, hG, ?_⟩
  filter_upwards [hFchart, continuous_subtype_val.continuousAt.eventually hGin] with q hq hGq hqs
  refine ⟨hq hqs, ?_⟩
  rw [hq hqs]
  apply hGq
  have hpA : p.val ∈ A := convexHull_subset_affineSpan _ hp
  have hqA : q.val ∈ A := convexHull_subset_affineSpan _ hqs
  exact A.vsub_mem_direction hqA hpA

private theorem smoothTriangulation_discrete {n : ℕ} (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [CompactSpace M] [DiscreteTopology M] :
    ∃ (m : ℕ) (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))),
      K.faces.Finite ∧ ∃ f : K.space ≃ₜ M, SmoothSimplexCharts (n := n) K f := by
  classical
  letI : Finite M := finite_of_compact_of_discrete
  letI : Fintype M := Fintype.ofFinite M
  let m := Fintype.card M
  obtain ⟨v, hv, _⟩ := exists_unit_vertices m
  let w : M → EuclideanSpace ℝ (Fin m) := v ∘ Fintype.equivFin M
  let P : PreAbstractSimplicialComplex (EuclideanSpace ℝ (Fin m)) :=
    { faces := range fun x : M => {w x}
      isRelLowerSet_faces := by
        rintro s ⟨x, rfl⟩
        refine ⟨Finset.singleton_nonempty _, fun t ht hne => ⟨x, ?_⟩⟩
        exact (hne.subset_singleton_iff.mp ht).symm }
  let K := SimplicialComplex.ofAffineIndependent (𝕜 := ℝ) P (hv.affineIndependent.range.mono (by
    intro y hy
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := mem_iUnion₂.mp hy
    exact ⟨Fintype.equivFin M x, (Finset.mem_singleton.mp hx).symm⟩))
  have hspace : K.space = range w := by
    ext y
    rw [SimplicialComplex.mem_space_iff]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, hx⟩
      refine ⟨x, ?_⟩
      symm
      simpa using hx
    · rintro ⟨x, rfl⟩
      exact ⟨{w x}, ⟨x, rfl⟩, by simp⟩
  have hw : Topology.IsEmbedding w :=
    (continuous_of_discreteTopology.isClosedEmbedding (hv.injective.comp (Fintype.equivFin M).injective)).isEmbedding
  let f := (Homeomorph.setCongr hspace).trans hw.toHomeomorph.symm
  letI : DiscreteTopology K.space := f.isEmbedding.discreteTopology
  refine ⟨m, K, finite_range _, f, fun s hs p hp => ?_⟩
  refine ⟨fun _ => extChartAt (𝓡 n) (f p) (f p), fun _ => p.val,
    contDiffAt_const, contDiffAt_const, ?_⟩
  rw [nhds_discrete]
  exact eventually_pure.mpr (fun _ => ⟨rfl, rfl⟩)

private theorem smoothTriangulation_zero (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] [CompactSpace M] :
    ∃ (m : ℕ) (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))),
      K.faces.Finite ∧ ∃ f : K.space ≃ₜ M, SmoothSimplexCharts (n := 0) K f := by
  letI : Subsingleton (EuclideanSpace ℝ (Fin 0)) := by
    constructor
    intro x y
    ext i
    exact Fin.elim0 i
  letI : DiscreteTopology M := ChartedSpace.discreteTopology (H := EuclideanSpace ℝ (Fin 0)) (M := M)
  exact smoothTriangulation_discrete M

section

open Function Topology
open scoped InnerProductSpace

section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private theorem normalEquation_of_isLocalMin {g : E → F} {x : E} {z : F}
    (hg : DifferentiableAt ℝ g x) (hx : IsLocalMin (fun y => ‖g y - z‖ ^ 2) x) :
    (ContinuousLinearMap.adjoint (fderiv ℝ g x)) (g x - z) = 0 := by
  let A := fderiv ℝ g x
  have hderiv := (hg.hasFDerivAt.sub_const z).norm_sq.fderiv
  rw [hx.fderiv_eq_zero] at hderiv
  let v := ContinuousLinearMap.adjoint A (g x - z)
  have h := congrFun (congrArg (fun T : E →L[ℝ] ℝ => ⇑T) hderiv) v
  have h' : 0 = 2 * inner ℝ (g x - z) (A v) := by simpa only [A, innerSL_apply_apply,
    ContinuousLinearMap.zero_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, two_nsmul, two_mul,
    ContinuousLinearMap.add_apply] using h
  rw [← ContinuousLinearMap.adjoint_inner_left] at h'
  change 0 = 2 * inner ℝ v v at h'
  rw [real_inner_self_eq_norm_sq] at h'
  have hv : ‖v‖ = 0 := by nlinarith
  exact norm_eq_zero.mp hv

set_option maxHeartbeats 650000 in
private theorem exists_local_normal_solver {g : E → F} {x : E}
    (hg : ContDiffAt ℝ 2 g x) (hI : Injective (fderiv ℝ g x)) :
    ∃ P : F → E, ContDiffAt ℝ 1 P (g x) ∧ P (g x) = x ∧
      ∀ᶠ q : F × E in 𝓝 (g x, x),
        (ContinuousLinearMap.adjoint (fderiv ℝ g q.2)) (g q.2 - q.1) = 0 ↔
          P q.1 = q.2 := by
  let adj : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := F)).toContinuousLinearEquiv.toContinuousLinearMap
  let A := fderiv ℝ g x
  let a : F × E → F →L[ℝ] E := fun q => adj (fderiv ℝ g q.2)
  let b : F × E → F := fun q => g q.2 - q.1
  let ψ : F × E → E := fun q => a q (b q)
  let q₀ : F × E := (g x, x)
  have hq : b q₀ = 0 := sub_self _
  have hψ₀ : ψ q₀ = 0 := by simp [ψ, hq]
  have hg₁ : ContDiffAt ℝ 1 g x := hg.of_le (by norm_num)
  have ha₁ : ContDiffAt ℝ 1 a q₀ := adj.contDiff.contDiffAt.comp q₀
    ((hg.fderiv_right (m := 1) (by norm_num)).comp q₀ contDiffAt_snd)
  have hb₁ : ContDiffAt ℝ 1 b q₀ := (hg₁.comp q₀ contDiffAt_snd).sub contDiffAt_fst
  have hψ₁ : ContDiffAt ℝ 1 ψ q₀ := ha₁.clm_apply hb₁
  let D := A.comp (ContinuousLinearMap.snd ℝ F E) - ContinuousLinearMap.fst ℝ F E
  have hbD : HasFDerivAt b D q₀ :=
    ((hg₁.differentiableAt one_ne_zero).hasFDerivAt.comp q₀
      (ContinuousLinearMap.snd ℝ F E).hasFDerivAt).sub
      (ContinuousLinearMap.fst ℝ F E).hasFDerivAt
  have hψD : HasFDerivAt ψ ((adj A).comp D) q₀ := by
    have h := (ha₁.differentiableAt one_ne_zero).hasFDerivAt.clm_apply hbD
    simpa only [a, ← show a q₀ = adj A from rfl, hq, map_zero, add_zero] using h
  let T := (adj A).comp A
  have hT : fderiv ℝ ψ q₀ ∘L ContinuousLinearMap.inr ℝ F E = T := by
    rw [hψD.fderiv]
    ext w
    change (adj A) (A w - 0) = (adj A) (A w)
    rw [sub_zero]
  have hTI : Injective T := by
    apply (LinearMap.ker_eq_bot (f := T.toLinearMap)).mp
    change T.ker = ⊥
    rw [show T = (ContinuousLinearMap.adjoint A).comp A from rfl,
      ContinuousLinearMap.ker_adjoint_comp_self]
    exact LinearMap.ker_eq_bot.mpr hI
  let e : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective T.toLinearMap
      ⟨hTI, LinearMap.injective_iff_surjective.mp hTI⟩).toContinuousLinearEquiv
  have hInv : (fderiv ℝ ψ q₀ ∘L ContinuousLinearMap.inr ℝ F E).IsInvertible := by
    rw [hT]
    exact ContinuousLinearMap.isInvertible_equiv (f := e)
  refine ⟨hψ₁.implicitFunction one_ne_zero hInv, hψ₁.contDiffAt_implicitFunction one_ne_zero hInv,
    hψ₁.implicitFunction_apply_self one_ne_zero hInv, ?_⟩
  have he := hψ₁.eventually_apply_eq_iff_implicitFunction one_ne_zero hInv
  rw [hψ₀] at he
  exact he

set_option maxHeartbeats 600000 in
private theorem nearest_contDiffAt_of_parametrization
    {S : Set F} {r : F → F}
    (hr : ∀ z, r z ∈ S ∧ ∀ a ∈ S, dist (r z) z ≤ dist a z)
    {g : E → F} {x : E} {U : Set E} {V : Set F} {v : F → E}
    (hU : IsOpen U) (hx : x ∈ U) (hV : V ∈ 𝓝 (g x))
    (hcover : S ∩ V ⊆ g '' U) (hmap : MapsTo g U S)
    (hInv : LeftInvOn v g U) (hv : ContinuousWithinAt v (g '' U) (g x))
    (hg : ContDiffAt ℝ 2 g x) (hgU : DifferentiableOn ℝ g U)
    (hI : Injective (fderiv ℝ g x)) :
    ContDiffAt ℝ 1 r (g x) ∧ ContDiffAt ℝ 1 (v ∘ r) (g x) := by
  have hnear : Tendsto r (𝓝 (g x)) (𝓝 (g x)) := by
    apply Metric.tendsto_nhds_nhds.mpr
    intro δ hδ
    refine ⟨δ / 2, by positivity, fun z hz => ?_⟩
    have hdist : dist (r z) (g x) ≤ dist (g x) z + dist z (g x) :=
      (dist_triangle (r z) z (g x)).trans (add_le_add ((hr z).2 (g x) (hmap hx)) le_rfl)
    rw [dist_comm (g x) z] at hdist
    linarith
  have hrU : ∀ᶠ z in 𝓝 (g x), r z ∈ g '' U := by
    filter_upwards [hnear.eventually_mem hV] with z hz
    exact hcover ⟨(hr z).1, hz⟩
  have hvx : v (g x) = x := hInv hx
  have hparam : Tendsto (v ∘ r) (𝓝 (g x)) (𝓝 x) := by
    have hvr : Tendsto r (𝓝 (g x)) (𝓝[g '' U] (g x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hnear, hrU⟩
    simpa only [hvx] using hv.tendsto.comp hvr
  obtain ⟨P, hP, hPx, he⟩ := exists_local_normal_solver hg hI
  have hpair : Tendsto (fun z => (z, v (r z))) (𝓝 (g x)) (𝓝 (g x, x)) :=
    tendsto_id.prodMk_nhds hparam
  have hlocal : ∀ᶠ z in 𝓝 (g x), P z = v (r z) ∧ g (P z) = r z := by
    filter_upwards [hpair.eventually he, hrU] with z hEq hz
    obtain ⟨y, hy, heq⟩ := hz
    have hy' : v (r z) = y := heq ▸ hInv hy
    have hminimum : IsLocalMin (fun a => ‖g a - z‖ ^ 2) y := by
      filter_upwards [hU.mem_nhds hy] with w hw
      have hdist := (hr z).2 (g w) (hmap hw)
      rw [← heq, dist_eq_norm, dist_eq_norm] at hdist
      exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
    have hNormal := normalEquation_of_isLocalMin
      ((hgU y hy).differentiableAt (hU.mem_nhds hy)) hminimum
    rw [hy'] at hEq
    have hEq' := hEq.mp hNormal
    exact ⟨hEq'.trans hy'.symm, by rw [hEq', heq]⟩
  have hgP : ContDiffAt ℝ 1 g (P (g x)) := by
    rw [hPx]
    exact hg.of_le (by norm_num)
  have hcomp : ContDiffAt ℝ 1 (g ∘ P) (g x) := hgP.comp (g x) hP
  exact ⟨hcomp.congr_of_eventuallyEq (hlocal.mono fun _ hz => hz.2.symm),
    hP.congr_of_eventuallyEq (hlocal.mono fun _ hz => hz.1.symm)⟩
end

set_option maxHeartbeats 800000 in
private theorem exists_smooth_nearest_retraction {n d : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin d)}
    (he : ContMDiff (𝓡 n) (𝓡 d) ∞ e) (hE : IsClosedEmbedding e)
    (hI : ∀ p : M, Injective (mfderiv (𝓡 n) (𝓡 d) e p)) :
    ∃ R : EuclideanSpace ℝ (Fin d) → M, LeftInverse R e ∧
      (∀ z p, dist (e (R z)) z ≤ dist (e p) z) ∧
      ∀ p : M, ContDiffAt ℝ 1 (e ∘ R) (e p) ∧
        ContDiffAt ℝ 1 (extChartAt (𝓡 n) p ∘ R) (e p) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let F := EuclideanSpace ℝ (Fin d)
  have hn (z : F) : ∃ p : M, ∀ q : M, dist (e p) z ≤ dist (e q) z := by
    obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn (f := fun p => dist (e p) z)
      (univ_nonempty : (univ : Set M).Nonempty) (he.continuous.dist continuous_const).continuousOn
    exact ⟨p, fun q => hp (mem_univ q)⟩
  choose R hR using hn
  have hleft : LeftInverse R e := by
    intro p
    apply hE.injective
    exact dist_eq_zero.mp (le_antisymm ((hR (e p) p).trans_eq (dist_self _)) dist_nonneg)
  refine ⟨R, hleft, hR, ?_⟩
  intro p
  let φ := extChartAt (𝓡 n) p
  let U : Set E := φ.target
  let x : E := φ p
  let g : E → F := e ∘ φ.symm
  let w : F → M := invFun e
  let v : F → E := φ ∘ w
  let r : F → F := e ∘ R
  have hφ : p ∈ φ.source := mem_extChartAt_source p
  have hx : x ∈ U := φ.map_source hφ
  have hU : IsOpen U := isOpen_extChartAt_target p
  have hgx : g x = e p := congrArg e (φ.left_inv hφ)
  have hw : LeftInverse w e := leftInverse_invFun hE.injective
  obtain ⟨V, hVopen, hVeq⟩ := hE.isEmbedding.isInducing.isOpen_iff.mp (isOpen_extChartAt_source (I := 𝓡 n) p)
  have hpV : e p ∈ V := by
    change p ∈ e ⁻¹' V
    rwa [hVeq]
  have hV : V ∈ 𝓝 (g x) := hgx ▸ hVopen.mem_nhds hpV
  have hcover : range e ∩ V ⊆ g '' U := by
    rintro z ⟨⟨y, rfl⟩, hz⟩
    have hs : y ∈ φ.source := by
      rw [← hVeq]
      exact hz
    exact ⟨φ y, φ.map_source hs, congrArg e (φ.left_inv hs)⟩
  have hmap : MapsTo g U (range e) := fun y _ => ⟨φ.symm y, rfl⟩
  have hInv : LeftInvOn v g U := by
    intro y hy
    change φ (w (e (φ.symm y))) = y
    rw [hw, φ.right_inv hy]
  have hv : ContinuousWithinAt v (g '' U) (g x) := by
    have hwcont : ContinuousWithinAt w (g '' U) (g x) := by
      apply hE.tendsto_nhds_iff.mpr
      have heq : (e ∘ w) =ᶠ[𝓝[g '' U] (g x)] id := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        obtain ⟨y, _, rfl⟩ := hz
        change e (w (e (φ.symm y))) = _
        rw [hw]
        rfl
      rw [hgx] at heq
      rw [hgx, hw]
      exact (tendsto_id'.mpr nhdsWithin_le_nhds).congr' heq.symm
    have hφcont : ContinuousAt φ (w (g x)) := by
      rw [hgx, hw]
      exact continuousAt_extChartAt' hφ
    exact hφcont.comp_continuousWithinAt hwcont
  have hgU : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g U :=
    he.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)
  have htwo : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  have hnz : (∞ : ℕ∞ω) ≠ 0 := fun h => ENat.top_ne_zero (WithTop.coe_injective h)
  have hg2 : ContDiffAt ℝ 2 g x :=
    ((hgU x hx).contMDiffAt (hU.mem_nhds hx)).contDiffAt.of_le htwo
  have hgdiff : DifferentiableOn ℝ g U := hgU.contDiffOn.differentiableOn hnz
  have hgI : Injective (fderiv ℝ g x) := by
    rw [← mfderiv_eq_fderiv]
    have hφdiff : MDifferentiableAt 𝓘(ℝ, E) (𝓡 n) φ.symm x :=
      ((contMDiffWithinAt_extChartAt_symm_target p hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt hnz
    rw [mfderiv_comp x (he.contMDiffAt.mdifferentiableAt hnz) hφdiff]
    have hderiv := isInvertible_mfderivWithin_extChartAt_symm hx
    rw [(𝓡 n).range_eq_univ, mfderivWithin_univ] at hderiv
    obtain ⟨L, hL⟩ := hderiv
    rw [← hL]
    exact (hI (φ.symm x)).comp L.injective
  have hmin (z : F) : r z ∈ range e ∧ ∀ a ∈ range e, dist (r z) z ≤ dist a z := by
    refine ⟨⟨R z, rfl⟩, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact hR z q
  obtain ⟨hr, hres⟩ := nearest_contDiffAt_of_parametrization hmin hU hx hV hcover hmap hInv hv hg2 hgdiff hgI
  rw [hgx] at hr hres
  refine ⟨hr, ?_⟩
  have hEq : extChartAt (𝓡 n) p ∘ R = v ∘ r := by
    funext z
    change φ (R z) = φ (w (e (R z)))
    rw [hw]
  rw [hEq]
  exact hres

private theorem exists_open_smooth_nearest_retraction {n d : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin d)}
    (he : ContMDiff (𝓡 n) (𝓡 d) ∞ e) (hE : IsClosedEmbedding e)
    (hI : ∀ p : M, Injective (mfderiv (𝓡 n) (𝓡 d) e p)) :
    ∃ (R : EuclideanSpace ℝ (Fin d) → M) (U : Set (EuclideanSpace ℝ (Fin d))),
      LeftInverse R e ∧ IsOpen U ∧ range e ⊆ U ∧ ContMDiffOn (𝓡 d) (𝓡 n) 1 R U ∧
      (∀ z p, dist (e (R z)) z ≤ dist (e p) z) ∧
      (∀ p, ContDiffAt ℝ 1 (e ∘ R) (e p)) := by
  obtain ⟨R, hleft, hnearest, hR⟩ := exists_smooth_nearest_retraction he hE hI
  let U := {z | ∀ᶠ w in 𝓝 z, ContMDiffAt (𝓡 d) (𝓡 n) 1 R w}
  refine ⟨R, U, hleft, isOpen_setOfPred_eventually_nhds, ?_, ?_, hnearest, fun p => (hR p).1⟩
  · rintro z ⟨p, rfl⟩
    have hone : (1 : ℕ∞ω) ≠ (∞ : ℕ∞ω) := fun h => ENat.top_ne_one (WithTop.coe_injective h.symm)
    have hrcont : ContinuousAt R (e p) := hE.tendsto_nhds_iff.mpr (hR p).1.continuousAt
    have hchart : ∀ᶠ z in 𝓝 (e p), R z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source := by
      apply hrcont
      rw [hleft p]
      exact (chartAt _ p).open_source.mem_nhds (mem_chart_source _ p)
    filter_upwards [(hR p).1.eventually hone, (hR p).2.eventually hone, hchart]
      with z hz hzc hzs
    exact (contMDiffAt_iff_target_of_mem_source (I := 𝓡 d) (I' := 𝓡 n) hzs).mpr
      ⟨hE.tendsto_nhds_iff.mpr hz.continuousAt, hzc.contMDiffAt⟩
  · intro z hz
    exact (show ∀ᶠ w in 𝓝 z, ContMDiffAt (𝓡 d) (𝓡 n) 1 R w from hz).self_of_nhds.contMDiffWithinAt

end

section

open Function Topology

section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

set_option maxHeartbeats 650000 in
private theorem exists_orthogonal_graph_chart
    {g : E → F} {a : E} {S : Set F}
    (hg : ContDiffAt ℝ 1 g a) (hgi : Injective (fderiv ℝ g a))
    (hS : ∀ᶠ y in 𝓝 a, g y ∈ S)
    (hlocal : ∀ V ∈ 𝓝 a, g '' V ∈ 𝓝[S] (g a)) :
    ∃ (P : F →L[ℝ] E) (L : E →L[ℝ] F) (ψ : E → F),
      ‖P‖ ≤ 1 ∧ Isometry L ∧ P.comp L = ContinuousLinearMap.id ℝ E ∧ ψ 0 = g a ∧
      ContDiffAt ℝ 1 ψ 0 ∧ HasFDerivAt ψ L 0 ∧
      (∀ᶠ y in 𝓝 (0 : E), ψ y ∈ S ∧ P (ψ y - g a) = y) ∧
      (∀ᶠ z in 𝓝[S] (g a), ψ (P (z - g a)) = z) := by
  let A := fderiv ℝ g a
  let T := LinearMap.range A.toLinearMap
  have hT : Module.finrank ℝ T = Module.finrank ℝ E := LinearMap.finrank_range_of_inj hgi
  let e : T ≃ₗᵢ[ℝ] E :=
    (stdOrthonormalBasis ℝ T).repr.trans
      ((stdOrthonormalBasis ℝ E).reindex (finCongr hT.symm)).repr.symm
  let P := e.toLinearIsometry.toContinuousLinearMap.comp T.orthogonalProjectionOnto
  let L := T.subtypeL.comp e.symm.toLinearIsometry.toContinuousLinearMap
  have hP : ‖P‖ ≤ 1 := by
    apply P.opNorm_le_bound zero_le_one
    intro z
    change ‖e (T.orthogonalProjectionOnto z)‖ ≤ _
    rw [e.norm_map, one_mul]
    exact T.norm_orthogonalProjectionOnto_apply_le z
  have hL : Isometry L := isometry_subtype_coe.comp e.symm.isometry
  have hstar (x : E) : T.starProjection (A x) = A x :=
    T.starProjection_eq_self_iff.mpr (show A x ∈ T from ⟨x, rfl⟩)
  have hPA : Injective (P.comp A) := by
    intro x y hxy
    apply hgi
    have h := congrArg (fun v : E => (e.symm v : F)) hxy
    change (e.symm (e (T.orthogonalProjectionOnto (A x))) : F) =
      (e.symm (e (T.orthogonalProjectionOnto (A y))) : F) at h
    simp only [e.symm_apply_apply] at h
    change T.starProjection (A x) = T.starProjection (A y) at h
    rw [hstar, hstar] at h
    exact h
  let B : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo (P.comp A).toLinearMap hPA).toContinuousLinearEquiv
  have hB : (B : E →L[ℝ] E) = P.comp A := rfl
  have hLB : L.comp (B : E →L[ℝ] E) = A := by
    apply ContinuousLinearMap.ext
    intro x
    have h : L (P (A x)) = T.starProjection (A x) := by
      change (e.symm (e (T.orthogonalProjectionOnto (A x))) : F) = _
      rw [e.symm_apply_apply]
      rfl
    rw [ContinuousLinearMap.comp_apply, hB]
    change L (P (A x)) = A x
    rw [h, hstar]
  have hPL : P.comp L = ContinuousLinearMap.id ℝ E := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := B.surjective x
    have hy : L (B y) = A y := congrArg (fun T : E →L[ℝ] F => T y) hLB
    change P (L (B y)) = B y
    rw [hy]
    rfl
  let f (u : E) := P (g u - g a)
  have hfa : f a = 0 := by simp [f]
  have hF : ContDiffAt ℝ 1 f a :=
    P.contDiff.contDiffAt.comp a (hg.sub contDiffAt_const)
  have hDg : HasFDerivAt g A a := (hg.differentiableAt one_ne_zero).hasFDerivAt
  have hDf : HasFDerivAt f (B : E →L[ℝ] E) a := by
    rw [hB]
    exact P.hasFDerivAt.comp a (hDg.sub_const (g a))
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let v := hF.localInverse hDf one_ne_zero
  have hva : v 0 = a := hfa ▸ hF.localInverse_apply_image hDf one_ne_zero
  have hv : ContDiffAt ℝ 1 v 0 := hfa ▸ hF.to_localInverse hDf one_ne_zero
  have hDv : HasFDerivAt v (B.symm : E →L[ℝ] E) 0 := by
    rw [← hfa]
    exact ((hF.hasStrictFDerivAt' hDf one_ne_zero).to_localInverse).hasFDerivAt
  have hψD : HasFDerivAt (g ∘ v) L 0 := by
    have hcomp : A.comp (B.symm : E →L[ℝ] E) = L := by
      rw [← hLB]
      ext x
      change L (B (B.symm x)) = _
      rw [B.apply_symm_apply]
    rw [← hcomp]
    exact (show HasFDerivAt g A (v 0) from hva.symm ▸ hDg).comp 0 hDv
  refine ⟨P, L, g ∘ v, hP, hL, hPL, congrArg g hva, ?_, hψD, ?_, ?_⟩
  · exact (show ContDiffAt ℝ 1 g (v 0) from hva.symm ▸ hg).comp 0 hv
  · have hvS : ∀ᶠ y in 𝓝 (0 : E), g (v y) ∈ S :=
      hv.continuousAt.eventually (hva.symm ▸ hS)
    have hright : ∀ᶠ y in 𝓝 (0 : E), f (v y) = y :=
      hfa ▸ (hF.hasStrictFDerivAt' hDf one_ne_zero).eventually_right_inverse
    exact hvS.and hright
  · have hleft : ∀ᶠ y in 𝓝 a, v (f y) = y :=
      (hF.hasStrictFDerivAt' hDf one_ne_zero).eventually_left_inverse
    filter_upwards [hlocal _ hleft] with z hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact congrArg g hy

end

section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private structure GraphChart (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set F) (r : F → F) (p : F) (ρ ε : ℝ) where
  proj : F →L[ℝ] E
  inclusion : E →L[ℝ] F
  graph : E → F
  proj_norm : ‖proj‖ ≤ 1
  inclusion_isometry : Isometry inclusion
  proj_inclusion : proj.comp inclusion = ContinuousLinearMap.id ℝ E
  graph_zero : graph 0 = p
  coords : ∀ x ∈ Metric.closedBall (0 : E) ρ,
    graph x ∈ S ∧ proj (graph x - p) = x ∧ ContDiffAt ℝ 1 graph x ∧
      ‖fderiv ℝ graph x - inclusion‖ ≤ ε
  points : ∀ z ∈ Metric.closedBall p ρ, z ∈ S → graph (proj (z - p)) = z
  retract : ∀ z ∈ Metric.closedBall p ρ, ContDiffAt ℝ 1 r z ∧
    ‖(proj.comp (fderiv ℝ r z)).comp inclusion - ContinuousLinearMap.id ℝ E‖ ≤ ε

private def graphChart_shrink {S : Set F} {r : F → F} {p : F} {ρ τ ε : ℝ}
    (G : GraphChart E S r p ρ ε) (hτρ : τ ≤ ρ) : GraphChart E S r p τ ε :=
  {
    proj := G.proj
    inclusion := G.inclusion
    graph := G.graph
    proj_norm := G.proj_norm
    inclusion_isometry := G.inclusion_isometry
    proj_inclusion := G.proj_inclusion
    graph_zero := G.graph_zero
    coords := fun x hx => G.coords x (Metric.closedBall_subset_closedBall hτρ hx)
    points := fun z hz => G.points z (Metric.closedBall_subset_closedBall hτρ hz)
    retract := fun z hz => G.retract z (Metric.closedBall_subset_closedBall hτρ hz) }

private noncomputable def graphChart_recenter {S : Set F} {r : F → F} {p q : F} {ρ τ ε : ℝ}
    (G : GraphChart E S r p ρ ε) (hq : q ∈ S) (hτ : 0 ≤ τ) (hd : dist q p + τ ≤ ρ) :
    GraphChart E S r q τ ε := by
  let u := G.proj (q - p)
  have hu : ‖u‖ ≤ dist q p := by
    rw [dist_eq_norm]
    exact (G.proj.le_opNorm _).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right G.proj_norm (norm_nonneg (q - p)))
  have hqρ : q ∈ Metric.closedBall p ρ :=
    Metric.mem_closedBall.mpr (by linarith only [hd, hτ])
  refine ⟨G.proj, G.inclusion, fun v => G.graph (v + u), G.proj_norm, G.inclusion_isometry,
    G.proj_inclusion, by simpa only [zero_add] using G.points q hqρ hq, ?_, ?_, ?_⟩
  · intro x hx
    have hxρ : x + u ∈ Metric.closedBall (0 : E) ρ := by
      rw [mem_closedBall_zero_iff] at hx ⊢
      exact (norm_add_le _ _).trans (by linarith only [hx, hu, hd])
    obtain ⟨hmem, hφ, hdiff, hD⟩ := G.coords _ hxρ
    refine ⟨hmem, ?_, hdiff.comp x (contDiffAt_id.add contDiffAt_const), ?_⟩
    · change G.proj (G.graph (x + u) - q) = x
      have heq : G.graph (x + u) - q = (G.graph (x + u) - p) - (q - p) := by abel
      rw [heq, map_sub, hφ, add_sub_cancel_right]
    · have hchain := (hdiff.differentiableAt one_ne_zero).hasFDerivAt.comp x
        ((hasFDerivAt_id x).add_const u)
      rw [ContinuousLinearMap.comp_id] at hchain
      have hh : fderiv ℝ (fun v => G.graph (v + u)) x = fderiv ℝ G.graph (x + u) := hchain.fderiv
      rwa [hh]
  · intro z hz hzS
    have hzρ : z ∈ Metric.closedBall p ρ :=
      (dist_triangle z q p).trans (by linarith only [Metric.mem_closedBall.mp hz, hd])
    change G.graph (G.proj (z - q) + u) = z
    have heq : G.proj (z - q) + u = G.proj (z - p) := by rw [← map_add]; congr 1; abel
    rw [heq]
    exact G.points z hzρ hzS
  · intro z hz
    exact G.retract z ((dist_triangle z q p).trans (by linarith only [Metric.mem_closedBall.mp hz, hd]))

set_option maxHeartbeats 650000 in
private theorem exists_graphChart_at {S : Set F} {r : F → F}
    {g : E → F} {a : E}
    (hg : ContDiffAt ℝ 1 g a) (hgi : Injective (fderiv ℝ g a))
    (hS : ∀ᶠ y in 𝓝 a, g y ∈ S)
    (hlocal : ∀ V ∈ 𝓝 a, g '' V ∈ 𝓝[S] (g a))
    (hr : ContDiffAt ℝ 1 r (g a)) (hrid : EqOn r id S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, Nonempty (GraphChart E S r (g a) ρ ε) := by
  obtain ⟨P, L, ψ, hP, hL, hPL, h0, hψ, hD, hψS, hSψ⟩ :=
    exists_orthogonal_graph_chart hg hgi hS hlocal
  have hDr : (fderiv ℝ r (g a)).comp L = L := by
    have hrD : HasFDerivAt r (fderiv ℝ r (g a)) (ψ 0) :=
      h0.symm ▸ (hr.differentiableAt one_ne_zero).hasFDerivAt
    have hchain := hrD.comp (0 : E) hD
    apply hchain.unique
    apply hD.congr_of_eventuallyEq
    filter_upwards [hψS] with x hx
    exact hrid hx.1
  have hOne : (P.comp (fderiv ℝ r (g a))).comp L = ContinuousLinearMap.id ℝ E := by
    rw [ContinuousLinearMap.comp_assoc, hDr, hPL]
  have hψLip : ∀ᶠ x in 𝓝 (0 : E), ‖fderiv ℝ ψ x - L‖ < ε := by
    have hcont := ((hψ.continuousAt_fderiv (by norm_num)).sub
      (continuousAt_const (y := L))).norm
    apply hcont (Iio_mem_nhds _)
    simpa [hD.fderiv] using hε
  have hrLip : ∀ᶠ z in 𝓝 (g a),
      ‖(P.comp (fderiv ℝ r z)).comp L - ContinuousLinearMap.id ℝ E‖ < ε := by
    have hc0 : ContinuousAt (fun z => P.comp (fderiv ℝ r z)) (g a) :=
      (continuousAt_const (y := P)).clm_comp (hr.continuousAt_fderiv (by norm_num))
    have hc := hc0.clm_comp (continuousAt_const (y := L))
    have hn := (hc.sub (continuousAt_const (y := ContinuousLinearMap.id ℝ E))).norm
    apply hn (Iio_mem_nhds _)
    change ‖(P.comp (fderiv ℝ r (g a))).comp L - ContinuousLinearMap.id ℝ E‖ < ε
    simpa only [hOne, sub_self, norm_zero] using hε
  have hone : (1 : ℕ∞ω) ≠ (∞ : ℕ∞ω) := fun h =>
    ENat.top_ne_one (WithTop.coe_injective h.symm)
  obtain ⟨α, hα, hαsub⟩ := Metric.mem_nhds_iff.mp (hψS.and ((hψ.eventually hone).and hψLip))
  obtain ⟨β, hβ, hβsub⟩ := Metric.mem_nhds_iff.mp ((hr.eventually hone).and hrLip)
  obtain ⟨γ, hγ, hγsub⟩ := Metric.mem_nhdsWithin_iff.mp hSψ
  let ρ := min α (min β γ) / 2
  have hρ : 0 < ρ := half_pos (lt_min hα (lt_min hβ hγ))
  have ha : ρ < α := (half_lt_self (lt_min hα (lt_min hβ hγ))).trans_le (min_le_left ..)
  have hb : ρ < β := (half_lt_self (lt_min hα (lt_min hβ hγ))).trans_le
    ((min_le_right ..).trans (min_le_left ..))
  have hc : ρ < γ := (half_lt_self (lt_min hα (lt_min hβ hγ))).trans_le
    ((min_le_right ..).trans (min_le_right ..))
  refine ⟨ρ, hρ, ⟨⟨P, L, ψ, hP, hL, hPL, h0, ?_, ?_, ?_⟩⟩⟩
  · intro x hx
    obtain ⟨⟨hxs, hxp⟩, hd, hn⟩ := hαsub (show x ∈ Metric.ball 0 α from
      (Metric.mem_closedBall.mp hx).trans_lt ha)
    exact ⟨hxs, hxp, hd, hn.le⟩
  · intro z hz hzs
    exact hγsub ⟨(Metric.mem_closedBall.mp hz).trans_lt hc, hzs⟩
  · intro z hz
    obtain ⟨hd, hn⟩ := hβsub (show z ∈ Metric.ball (g a) β from
      (Metric.mem_closedBall.mp hz).trans_lt hb)
    exact ⟨hd, hn.le⟩

private theorem exists_uniform_graphChart {S : Set F} (hS : IsCompact S)
    {r : F → F} {ε : ℝ}
    (H : ∀ p ∈ S, ∃ ρ > 0, Nonempty (GraphChart E S r p ρ ε)) :
    ∃ ρ > 0, ∀ p ∈ S, Nonempty (GraphChart E S r p ρ ε) := by
  classical
  choose ρ hρ G using fun p : S => H p p.property
  let U (p : S) := Metric.ball (p : F) (ρ p / 2)
  have hU : S ⊆ ⋃ p : S, U p := fun p hp =>
    mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (half_pos (hρ ⟨p, hp⟩))⟩
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hU
  obtain ⟨τ, hτ, hτt⟩ : ∃ τ > 0, ∀ p ∈ t, τ ≤ ρ p / 2 := by
    clear ht
    induction t using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert p t hp ih =>
      obtain ⟨τ, hτ, hτt⟩ := ih
      refine ⟨min τ (ρ p / 2), lt_min hτ (half_pos (hρ p)), ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hτt q hq)
  refine ⟨τ, hτ, fun p hp => ?_⟩
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (ht hp)
  obtain ⟨Gq⟩ := G q
  exact ⟨graphChart_recenter Gq hp hτ.le (by
    have h := Metric.mem_ball.mp hpq
    linarith only [h, hτt q hq])⟩

end

open Bundle Manifold Topology
open scoped Manifold NNReal

private theorem uniform_graphChart_of_embedding {n d : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin d)} (he : ContMDiff (𝓡 n) (𝓡 d) ∞ e)
    (hE : IsClosedEmbedding e)
    (hI : ∀ p : M, Injective (mfderiv (𝓡 n) (𝓡 d) e p))
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hr : ∀ p, ContDiffAt ℝ 1 r (e p)) (hrid : EqOn r id (range e))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ p : M,
      Nonempty (GraphChart (EuclideanSpace ℝ (Fin n)) (range e) r (e p) ρ ε) := by
  let E := EuclideanSpace ℝ (Fin n)
  let F := EuclideanSpace ℝ (Fin d)
  have hlocal (p : M) : ∃ ρ > 0, Nonempty (GraphChart E (range e) r (e p) ρ ε) := by
    let φ := extChartAt (𝓡 n) p
    let a := φ p
    let g : E → F := e ∘ φ.symm
    let w : F → M := invFun e
    have hw : LeftInverse w e := leftInverse_invFun hE.injective
    have hp : p ∈ φ.source := mem_extChartAt_source p
    have ha : a ∈ φ.target := φ.map_source hp
    have hU : φ.target ∈ 𝓝 a := (isOpen_extChartAt_target p).mem_nhds ha
    have hga : g a = e p := congrArg e (φ.left_inv hp)
    have hgU : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g φ.target :=
      he.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)
    have hg : ContDiffAt ℝ 1 g a :=
      ((hgU a ha).contMDiffAt hU).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    have hnz : (∞ : ℕ∞ω) ≠ 0 := fun h => ENat.top_ne_zero (WithTop.coe_injective h)
    have hgI : Injective (fderiv ℝ g a) := by
      rw [← mfderiv_eq_fderiv]
      have hφdiff : MDifferentiableAt 𝓘(ℝ, E) (𝓡 n) φ.symm a :=
        ((contMDiffWithinAt_extChartAt_symm_target p ha).contMDiffAt hU).mdifferentiableAt hnz
      rw [mfderiv_comp a (he.contMDiffAt.mdifferentiableAt hnz) hφdiff]
      have hderiv := isInvertible_mfderivWithin_extChartAt_symm ha
      rw [(𝓡 n).range_eq_univ, mfderivWithin_univ] at hderiv
      obtain ⟨L, hL⟩ := hderiv
      rw [← hL]
      exact (hI (φ.symm a)).comp L.injective
    have hwcont : Tendsto w (𝓝[range e] (g a)) (𝓝 p) := by
      apply hE.tendsto_nhds_iff.mpr
      have heq : (e ∘ w) =ᶠ[𝓝[range e] (g a)] id := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        obtain ⟨y, rfl⟩ := hz
        exact congrArg e (hw y)
      rw [hga] at heq ⊢
      exact (tendsto_id'.mpr nhdsWithin_le_nhds).congr' heq.symm
    have hl : ∀ V ∈ 𝓝 a, g '' V ∈ 𝓝[range e] (g a) := by
      intro V hV
      have hφcont : ContinuousAt φ p := continuousAt_extChartAt' hp
      have hmem : ∀ᶠ z in 𝓝[range e] (g a), φ (w z) ∈ V := (hφcont.tendsto.comp hwcont) hV
      have hsrc : ∀ᶠ z in 𝓝[range e] (g a), w z ∈ φ.source :=
        hwcont ((isOpen_extChartAt_source p).mem_nhds hp)
      filter_upwards [hmem, hsrc, self_mem_nhdsWithin] with z hz hzs hzR
      refine ⟨φ (w z), hz, ?_⟩
      obtain ⟨q, rfl⟩ := hzR
      change e (φ.symm (φ (w (e q)))) = e q
      rw [φ.left_inv hzs, hw]
    have hr' : ContDiffAt ℝ 1 r (g a) := hga.symm ▸ hr p
    obtain ⟨ρ, hρ, hG⟩ := exists_graphChart_at hg hgI
      (Eventually.of_forall fun y => mem_range_self (φ.symm y)) hl hr' hrid hε
    rw [hga] at hG
    exact ⟨ρ, hρ, hG⟩
  obtain ⟨ρ, hρ, h⟩ := exists_uniform_graphChart (E := E) (isCompact_range he.continuous)
    (by rintro p ⟨q, rfl⟩; exact hlocal q)
  exact ⟨ρ, hρ, fun p => h (e p) (mem_range_self p)⟩

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem graphChart_error_lipschitz {S : Set F} {r : F → F} {p : F}
    {ρ : ℝ} {ε : ℝ≥0} (G : GraphChart E S r p ρ ε) :
    LipschitzOnWith ε (fun x => G.graph x - G.inclusion x) (Metric.closedBall 0 ρ) := by
  refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x hx => ((G.coords x hx).2.2.1.differentiableAt one_ne_zero).sub
      G.inclusion.differentiableAt) ?_ (convex_closedBall _ _)
  intro x hx
  change ‖fderiv ℝ (G.graph - ⇑G.inclusion) x‖ ≤ (ε : ℝ)
  have h := ((G.coords x hx).2.2.1.differentiableAt one_ne_zero).hasFDerivAt.sub
    G.inclusion.hasFDerivAt
  rw [h.fderiv]
  exact (G.coords x hx).2.2.2

private theorem graphChart_dist_bounds {S : Set F} {r : F → F} {p : F}
    {ρ : ℝ} {ε : ℝ≥0} (G : GraphChart E S r p ρ ε)
    {x y : F} (hx : x ∈ Metric.closedBall p ρ) (hy : y ∈ Metric.closedBall p ρ)
    (hxS : x ∈ S) (hyS : y ∈ S) :
    dist (G.proj (x - p)) (G.proj (y - p)) ≤ dist x y ∧
      dist x y ≤ (1 + ε) * dist (G.proj (x - p)) (G.proj (y - p)) := by
  have hp (z : F) : ‖G.proj z‖ ≤ ‖z‖ := by
    calc
      ‖G.proj z‖ ≤ ‖G.proj‖ * ‖z‖ := G.proj.le_opNorm z
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right G.proj_norm (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  have hmem {z : F} (hz : z ∈ Metric.closedBall p ρ) :
      G.proj (z - p) ∈ Metric.closedBall (0 : E) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hp (z - p)).trans (by simpa [dist_eq_norm] using hz)
  refine ⟨?_, ?_⟩
  · rw [dist_eq_norm, ← map_sub, sub_sub_sub_cancel_right, dist_eq_norm]
    exact hp _
  · let a := G.proj (x - p)
    let b := G.proj (y - p)
    have h := (graphChart_error_lipschitz G).dist_le_mul a (hmem hx) b (hmem hy)
    have htri := dist_triangle (G.graph a) (G.graph b + G.inclusion (a - b)) (G.graph b)
    have h₁ : dist (G.graph a) (G.graph b + G.inclusion (a - b)) =
        dist (G.graph a - G.inclusion a) (G.graph b - G.inclusion b) := by
      rw [dist_eq_norm, dist_eq_norm, map_sub]
      congr 1
      abel
    have h₂ : dist (G.graph b + G.inclusion (a - b)) (G.graph b) = dist a b := by
      rw [dist_eq_norm, add_sub_cancel_left]
      have hi := G.inclusion_isometry.dist_eq (a - b) 0
      rw [map_zero, dist_zero_right, dist_zero_right] at hi
      rw [hi, dist_eq_norm]
    rw [h₁, h₂, G.points x hx hxS, G.points y hy hyS] at htri
    change dist x y ≤ (1 + (ε : ℝ)) * dist a b
    change dist (G.graph a - G.inclusion a) (G.graph b - G.inclusion b) ≤ (ε : ℝ) * dist a b at h
    rw [G.points x hx hxS, G.points y hy hyS] at h
    exact htri.trans (by rw [add_mul, one_mul, add_comm]; exact add_le_add_right h _)

end

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem graphChart_graph_dist_le {S : Set F} {r : F → F} {p : F}
    {ρ : ℝ} {ε : ℝ≥0} (G : GraphChart E S r p ρ ε) (hρ : 0 ≤ ρ)
    {x : E} (hx : x ∈ Metric.closedBall 0 ρ) :
    dist (G.graph x) p ≤ (1 + (ε : ℝ)) * ‖x‖ := by
  have he := (graphChart_error_lipschitz G).dist_le_mul x hx 0 (Metric.mem_closedBall_self hρ)
  rw [G.graph_zero, map_zero, sub_zero, dist_zero_right, dist_eq_norm] at he
  have hi := G.inclusion_isometry.dist_eq x 0
  rw [map_zero, dist_zero_right, dist_zero_right] at hi
  rw [dist_eq_norm]
  calc
    ‖G.graph x - p‖ = ‖(G.graph x - G.inclusion x - p) + G.inclusion x‖ := by
      congr 1
      abel
    _ ≤ _ := norm_add_le _ _
    _ ≤ (1 + (ε : ℝ)) * ‖x‖ := by rw [hi, add_mul, one_mul, add_comm]; exact add_le_add_right he _

private theorem graphChart_scaled_sqDist_error {S : Set F} {r : F → F} {p : F}
    {ρ : ℝ} {ε : ℝ≥0} (G : GraphChart E S r p ρ ε)
    {δ D : ℝ} (hδ : 0 < δ) {x y : F}
    (hx : x ∈ Metric.closedBall p ρ) (hy : y ∈ Metric.closedBall p ρ)
    (hxS : x ∈ S) (hyS : y ∈ S) (hD : dist x y / δ ≤ D) :
    |dist (δ⁻¹ • G.proj (x - p)) (δ⁻¹ • G.proj (y - p)) ^ 2 - (dist x y / δ) ^ 2| ≤
      2 * (ε : ℝ) * D ^ 2 := by
  let a := dist (δ⁻¹ • G.proj (x - p)) (δ⁻¹ • G.proj (y - p))
  let b := dist x y / δ
  have ha : 0 ≤ a := dist_nonneg
  have hb : 0 ≤ b := div_nonneg dist_nonneg hδ.le
  obtain ⟨hl, hu⟩ := graphChart_dist_bounds G hx hy hxS hyS
  have hd : a = dist (G.proj (x - p)) (G.proj (y - p)) / δ := by
    dsimp only [a]
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ), div_eq_inv_mul]
  have hab : a ≤ b := by rw [hd]; exact div_le_div_of_nonneg_right hl hδ.le
  have hba : b ≤ (1 + (ε : ℝ)) * a := by
    rw [hd, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hu hδ.le
  change |a ^ 2 - b ^ 2| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ ha hab 2))]
  have hdiff : b - a ≤ (ε : ℝ) * D := by
    have hm := mul_le_mul_of_nonneg_left (hab.trans hD) ε.coe_nonneg
    linarith
  have hadd : b + a ≤ 2 * D := by linarith
  calc
    -(a ^ 2 - b ^ 2) = (b - a) * (b + a) := by ring
    _ ≤ ((ε : ℝ) * D) * (2 * D) :=
      mul_le_mul hdiff hadd (add_nonneg hb ha) (mul_nonneg ε.coe_nonneg (hb.trans hD))
    _ = 2 * (ε : ℝ) * D ^ 2 := by ring

end

end

section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private theorem graphChart_coord_norm_le {S : Set F} {r : F → F} {a : F}
    {ρ ε : ℝ} (G : GraphChart E S r a ρ ε) {δ L : ℝ} (hδ : 0 < δ)
    {z : F} (hz : z ∈ Metric.closedBall a (L * δ)) :
    ‖δ⁻¹ • G.proj (z - a)‖ ≤ L := by
  have hnorm := (G.proj.le_opNorm (z - a)).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right G.proj_norm (norm_nonneg (z - a)))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ), ← div_eq_inv_mul,
    div_le_iff₀ hδ]
  exact hnorm.trans (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz)

private theorem graphChart_local_perturbation
    {S : Set F} {r : F → F} {a : F} {ρ : ℝ} {ε : ℝ≥0}
    (G : GraphChart E S r a ρ ε) {δ L η : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (hρ : (L + 1) * δ ≤ ρ) (hε : (ε : ℝ) ≤ 1) (hη : 2 * (ε : ℝ) * (2 * (L + 1)) ^ 2 < η) :
    ∃ P : F → E,
      (∀ z ∈ S ∩ Metric.closedBall a ((L + 1) * δ), ‖P z‖ ≤ L + 1) ∧
      (∀ x : E, ‖x‖ < 1 / 8 → ∃ z ∈ S, dist z a < δ / 4 ∧ P z = x) ∧
      (∀ z ∈ S ∩ Metric.closedBall a ((L + 1) * δ),
        ∀ w ∈ S ∩ Metric.closedBall a ((L + 1) * δ),
          dist (P z) (P w) ≤ dist z w / δ ∧
          |dist (P z) (P w) ^ 2 - (dist z w / δ) ^ 2| < η) := by
  let P (z : F) := δ⁻¹ • G.proj (z - a)
  have hρ0 : 0 ≤ ρ := (mul_nonneg (by positivity) hδ.le).trans hρ
  refine ⟨P, fun z hz => graphChart_coord_norm_le G hδ hz.2, ?_, ?_⟩
  · intro x hx
    have hnd : ‖δ • x‖ = δ * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    have hxρ : δ • x ∈ Metric.closedBall 0 ρ := by
      rw [Metric.mem_closedBall, dist_zero_right, hnd]
      apply le_trans _ hρ
      nlinarith [mul_lt_mul_of_pos_left hx hδ, mul_nonneg hL hδ.le]
    obtain ⟨hS, hP, _, _⟩ := G.coords _ hxρ
    refine ⟨G.graph (δ • x), hS, ?_, ?_⟩
    · have hh := graphChart_graph_dist_le G hρ0 hxρ
      rw [hnd] at hh
      have he := mul_le_mul_of_nonneg_right (show 1 + (ε : ℝ) ≤ 2 by linarith)
        (mul_nonneg hδ.le (norm_nonneg x))
      linarith [mul_lt_mul_of_pos_left hx hδ]
    · simp only [P, hP, ← mul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
  · intro z hz w hw
    have hzρ := Metric.closedBall_subset_closedBall hρ hz.2
    have hwρ := Metric.closedBall_subset_closedBall hρ hw.2
    refine ⟨?_, ?_⟩
    · dsimp only [P]
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ), ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (graphChart_dist_bounds G hzρ hwρ hz.1 hw.1).1 hδ.le
    · have hd : dist z w / δ ≤ 2 * (L + 1) := by
        rw [div_le_iff₀ hδ]
        have hh := dist_triangle z a w
        rw [dist_comm a w] at hh
        linarith [Metric.mem_closedBall.mp hz.2, Metric.mem_closedBall.mp hw.2]
      exact (graphChart_scaled_sqDist_error G hδ hzρ hwρ hz.1 hw.1 hd).trans_lt hη

end

section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private theorem graphChart_scaled_projection_lipschitz
    {S : Set F} {r : F → F} {a : F} {ρ ε δ : ℝ}
    (G : GraphChart E S r a ρ ε) (hδ : 0 < δ) (z w : F) :
    dist (δ⁻¹ • G.proj (z - a)) (δ⁻¹ • G.proj (w - a)) ≤ dist z w / δ := by
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ), div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hδ.le)
  rw [dist_eq_norm, ← G.proj.map_sub, sub_sub_sub_cancel_right, dist_eq_norm z w]
  exact (G.proj.le_opNorm (z - w)).trans
    (by simpa using mul_le_mul_of_nonneg_right G.proj_norm (norm_nonneg (z - w)))

private theorem graphChart_projected_sample_dense {S : Set F} {r : F → F} {a : F}
    {ρ δ R L : ℝ} {ε : ℝ≥0} (G : GraphChart E S r a ρ ε) (hδ : 0 < δ)
    (hR : 0 ≤ R) (hρ : R * δ ≤ ρ) (hL : (1 + (ε : ℝ)) * R + 5/4 ≤ L)
    {ι : Type*} (v : ι → F)
    (hcover : ∀ z ∈ S, ∃ i, dist z (v i) ≤ 5/4 * δ)
    (x : E) (hx : x ∈ Metric.closedBall 0 R) :
    ∃ i, v i ∈ Metric.closedBall a (L * δ) ∧ dist x (δ⁻¹ • G.proj (v i - a)) < 2 := by
  have hxR : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hnorm : ‖δ • x‖ = δ * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
  have hδx : δ • x ∈ Metric.closedBall 0 ρ := by
    rw [Metric.mem_closedBall, dist_zero_right, hnorm]
    exact (mul_le_mul_of_nonneg_left hxR hδ.le).trans (by rwa [mul_comm])
  obtain ⟨hzS, hproj, _, _⟩ := G.coords _ hδx
  obtain ⟨i, hi⟩ := hcover _ hzS
  have hgraph := graphChart_graph_dist_le G ((mul_nonneg hR hδ.le).trans hρ) hδx
  have hε : 0 ≤ (ε : ℝ) := ε.coe_nonneg
  have hu : dist (G.graph (δ • x)) a ≤ (1 + (ε : ℝ)) * (δ * R) :=
    hgraph.trans (by rw [hnorm]; gcongr)
  refine ⟨i, Metric.mem_closedBall.mpr ?_, ?_⟩
  · have hh := dist_triangle (v i) (G.graph (δ • x)) a
    rw [dist_comm (v i) (G.graph (δ • x))] at hh
    refine hh.trans ((add_le_add hi hu).trans ?_)
    calc
      5/4 * δ + (1 + ε) * (δ * R) = ((1 + ε) * R + 5/4) * δ := by ring
      _ ≤ L * δ := mul_le_mul_of_nonneg_right hL hδ.le
  · have hh := graphChart_scaled_projection_lipschitz G hδ (G.graph (δ • x)) (v i)
    rw [hproj, ← mul_smul, inv_mul_cancel₀ hδ.ne', one_smul] at hh
    exact hh.trans_lt ((div_le_iff₀ hδ).mpr hi |>.trans_lt (by norm_num))

end

section
open Matrix Function
open scoped RealInnerProductSpace

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

private theorem interior_preimage_paraboloid_eq_empty
    (A : AffineSubspace ℝ (E × ℝ)) (hA : A ≠ ⊤) :
    interior {x : E | (x, ‖x‖ ^ 2) ∈ A} = ∅ := by
  by_contra! h
  obtain ⟨x, hx⟩ := h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let ell (x : E) : E × ℝ := (x, ‖x‖ ^ 2)
  have hxA : ell x ∈ A := hball (Metric.mem_ball_self hr)
  have diff (y : E) (hy : y ∈ Metric.ball x r) : ell y - ell x ∈ A.direction :=
    A.vsub_mem_direction (hball hy) hxA
  obtain ⟨w, hw⟩ := exists_norm_eq E (show 0 ≤ r / 2 by positivity)
  have hw₁ : x + w ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hw]
    linarith
  have hw₂ : x - w ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hw]
    linarith
  have hv := A.direction.add_mem (diff (x + w) hw₁) (diff (x - w) hw₂)
  have hv' : (0, 2 * ‖w‖ ^ 2) ∈ A.direction := by
    convert hv using 1
    apply Prod.ext
    · simp [ell]
    · change 2 * ‖w‖ ^ 2 =
        (‖x + w‖ ^ 2 - ‖x‖ ^ 2) + (‖x - w‖ ^ 2 - ‖x‖ ^ 2)
      rw [norm_add_sq_real, norm_sub_sq_real]
      ring
  have hnonzero : 2 * ‖w‖ ^ 2 ≠ 0 := by rw [hw]; positivity
  have hvert (c : ℝ) : (0, c) ∈ A.direction := by
    convert A.direction.smul_mem (c / (2 * ‖w‖ ^ 2)) hv' using 1
    exact Prod.ext (smul_zero _).symm (by
      change c = c / (2 * ‖w‖ ^ 2) * (2 * ‖w‖ ^ 2)
      rw [div_mul_cancel₀ _ hnonzero])
  have hhor (v : E) : (v, 0) ∈ A.direction := by
    let t := r / (2 * (‖v‖ + 1))
    have ht : 0 < t := by dsimp [t]; positivity
    have hy : x + t • v ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht]
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [mul_nonneg hr.le (norm_nonneg v)]
    have hdiff := diff (x + t • v) hy
    have hh : (t • v, 0) ∈ A.direction := by
      convert A.direction.sub_mem hdiff (hvert (‖x + t • v‖ ^ 2 - ‖x‖ ^ 2)) using 1
      exact Prod.ext (by simp [ell]) (by simp [ell])
    convert A.direction.smul_mem t⁻¹ hh using 1
    exact Prod.ext (by change v = t⁻¹ • (t • v); rw [← mul_smul, inv_mul_cancel₀ ht.ne', one_smul])
      (by simp)
  have htop : A.direction = ⊤ := by
    apply top_unique
    rintro ⟨v, c⟩ _
    simpa using A.direction.add_mem (hhor v) (hvert c)
  exact hA ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨ell x, hxA⟩).mp htop)
end

section
variable {E G ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [Fintype ι] [DecidableEq ι]

private theorem affineIndependent_option_iff {p : ι → G} {x : G} :
    AffineIndependent ℝ (fun i : Option ι => i.elim x p) ↔
      LinearIndependent ℝ (fun i : ι => p i - x) := by
  classical
  let e : ι ≃ {i : Option ι // i ≠ none} :=
    Equiv.optionSubtype none ⟨Equiv.refl _, rfl⟩
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ none]
  exact (linearIndependent_equiv e).symm

private theorem det_gram_avoiding_affineSpan {p : ι → G} {x : G}
    (hp : AffineIndependent ℝ p) (hx : x ∉ affineSpan ℝ (range p)) :
    (Matrix.gram ℝ (fun i => p i - x)).det ≠ 0 := by
  classical
  let e : ι ≃ {i : Option ι // i ≠ none} :=
    Equiv.optionSubtype none ⟨Equiv.refl _, rfl⟩
  let q : Option ι → G := fun i => i.elim x p
  have hindep : AffineIndependent ℝ (fun i : {j : Option ι // j ≠ none} => q i) := by
    apply (affineIndependent_equiv e).mp
    exact hp
  have hrange : q '' {j | j ≠ none} = range p := by
    ext v
    constructor
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | none => exact (hj rfl).elim
      | some i => exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨some i, Option.some_ne_none i, rfl⟩
  have hnot : q none ∉ affineSpan ℝ (q '' {j | j ≠ none}) := by
    rw [hrange]
    exact hx
  exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr
    (affineIndependent_option_iff.mp (hindep.affineIndependent_of_notMem_span hnot))

private theorem continuous_det_gram {l : E → G} (hl : Continuous l) :
    Continuous (fun q : (ι → E) × E =>
      (Matrix.gram ℝ (fun i => l (q.1 i) - l q.2)).det) := by
  have hv (i : ι) : Continuous (fun q : (ι → E) × E => l (q.1 i) - l q.2) :=
    (hl.comp ((continuous_apply i).comp continuous_fst)).sub (hl.comp continuous_snd)
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  exact (hv i).inner (hv j)

private theorem interior_zero_det_gram_of_avoids_affineSpans
    [FiniteDimensional ℝ G] {l : E → G} {p : ι → E}
    (hl : ∀ A : AffineSubspace ℝ G, A ≠ ⊤ → interior {x | l x ∈ A} = ∅)
    (hp : AffineIndependent ℝ (l ∘ p)) (hc : Fintype.card ι ≤ Module.finrank ℝ G) :
    interior {x : E | (Matrix.gram ℝ (fun i => l (p i) - l x)).det = 0} = ∅ := by
  let A := affineSpan ℝ (range (l ∘ p))
  have hA : A ≠ ⊤ := by
    intro hA
    have heq := hp.affineSpan_eq_top_iff_card_eq_finrank_add_one.mp hA
    omega
  apply Set.eq_empty_of_subset_empty
  rw [← hl A hA]
  apply interior_mono
  intro x hx
  by_contra hnot
  exact (det_gram_avoiding_affineSpan (p := l ∘ p) hp hnot) hx
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]

private def paraboloidLift (x : E) : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x, ‖x‖ ^ 2)

private theorem continuous_paraboloidLift : Continuous (paraboloidLift (E := E)) :=
  (WithLp.prod_continuous_toLp 2 E ℝ).comp (continuous_id.prodMk (continuous_norm.pow 2))

private theorem interior_preimage_paraboloidLift_eq_empty
    (A : AffineSubspace ℝ (WithLp 2 (E × ℝ))) (hA : A ≠ ⊤) :
    interior {x : E | paraboloidLift x ∈ A} = ∅ := by
  let L := (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm
  let B := A.comap L.toAffineEquiv.toAffineMap
  apply interior_preimage_paraboloid_eq_empty B
  intro hB
  apply hA
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := L.surjective y
  have hx : x ∈ B := by simp [hB]
  exact hx

end

section
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

private noncomputable def paraboloidTranslation (a : E) : (E × ℝ) →ᵃ[ℝ] (E × ℝ) :=
  ((LinearMap.fst ℝ E ℝ).prod
      (LinearMap.snd ℝ E ℝ - (2 : ℝ) • (innerSL ℝ a).toLinearMap.comp (LinearMap.fst ℝ E ℝ))).toAffineMap
    + AffineMap.const ℝ (E × ℝ) (-a, ‖a‖ ^ 2)

private theorem paraboloidTranslation_injective (a : E) : Function.Injective (paraboloidTranslation a) := by
  rintro ⟨x, t⟩ ⟨y, u⟩ h
  have h₁ : x - a = y - a := by
    simpa [paraboloidTranslation, sub_eq_add_neg] using congrArg Prod.fst h
  have hxy := sub_left_inj.mp h₁
  subst y
  have h₂ : t - 2 * ⟪a, x⟫ + ‖a‖ ^ 2 = u - 2 * ⟪a, x⟫ + ‖a‖ ^ 2 := by
    simpa [paraboloidTranslation, innerSL_apply_apply] using congrArg Prod.snd h
  congr
  linarith

private theorem paraboloidTranslation_apply (a x : E) :
    paraboloidTranslation a (x, ‖x‖ ^ 2) = (x - a, ‖x - a‖ ^ 2) := by
  apply Prod.ext
  · simp [paraboloidTranslation, sub_eq_add_neg]
  · simp [paraboloidTranslation, innerSL_apply_apply, norm_sub_sq_real, real_inner_comm a x]

private theorem affineIndependent_paraboloid_shift (p : ι → E) (a : E) :
    AffineIndependent ℝ (fun i => paraboloidLift (p i - a)) ↔
      AffineIndependent ℝ (fun i => paraboloidLift (p i)) := by
  let L := (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toAffineEquiv.toAffineMap
  have hLin : Function.Injective L := (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.injective
  have h1 :
      (fun i => paraboloidLift (p i - a)) =
        L ∘ paraboloidTranslation a ∘ (fun i => (p i, ‖p i‖ ^ 2)) := by
    funext i
    simp only [Function.comp_apply, paraboloidTranslation_apply]
    rfl
  have h2 : (fun i => paraboloidLift (p i)) = L ∘ (fun i => (p i, ‖p i‖ ^ 2)) := rfl
  rw [h1, h2]
  constructor
  · intro h
    exact ((h.of_comp L).of_comp (paraboloidTranslation a)).map' L hLin
  · intro h
    exact ((h.of_comp L).map' _ (paraboloidTranslation_injective a)).map' L hLin

private theorem gram_paraboloid_anchor_ne_zero_iff (p : Option ι → E) :
    (Matrix.gram ℝ (fun i => paraboloidLift (p (some i) - p none))).det ≠ 0 ↔
      AffineIndependent ℝ (paraboloidLift ∘ p) := by
  let q : Option ι → WithLp 2 (E × ℝ) := fun i => paraboloidLift (p i - p none)
  have hq : q = fun i : Option ι => i.elim 0 (fun i => paraboloidLift (p (some i) - p none)) := by
    funext i
    cases i
    · simp [q, paraboloidLift]
    · rfl
  have hind := affineIndependent_paraboloid_shift p (p none)
  change AffineIndependent ℝ q ↔ _ at hind
  rw [hq, affineIndependent_option_iff] at hind
  change _ ↔ AffineIndependent ℝ (fun i => paraboloidLift (p i))
  rw [Matrix.det_gram_ne_zero_iff_linearIndependent]
  simpa only [sub_zero] using hind

end
section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem anchored_inner_eq (o x y : E) :
    ⟪x - o, y - o⟫ = (dist x o ^ 2 + dist y o ^ 2 - dist x y ^ 2) / 2 := by
  have h := norm_sub_sq_real (x - o) (y - o)
  rw [sub_sub_sub_cancel_right] at h
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith only [h]

private noncomputable def distanceGram (D : Option ι → Option ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => (D (some i) none + D (some j) none - D (some i) (some j)) / 2

private theorem distanceGram_sqDist (p : Option ι → E) :
    distanceGram (fun i j => dist (p i) (p j) ^ 2) =
      Matrix.gram ℝ (fun i => p (some i) - p none) := by
  ext i j
  exact (anchored_inner_eq _ _ _).symm

private noncomputable def liftedDistanceGram
    (D : Option ι → Option ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => distanceGram D i j + D (some i) none * D (some j) none

private theorem liftedDistanceGram_sqDist (p : Option ι → E) :
    liftedDistanceGram (fun i j => dist (p i) (p j) ^ 2) =
      Matrix.gram ℝ (fun i => WithLp.toLp 2
        ((p (some i) - p none), dist (p (some i)) (p none) ^ 2) :
        ι → WithLp 2 (E × ℝ)) := by
  ext i j
  simp only [liftedDistanceGram, distanceGram_sqDist, Matrix.gram_apply]
  rw [WithLp.prod_inner_apply]
  simp [mul_comm]


end

private theorem uniform_margin_with_open_constraints
    {P X J : Type*} [TopologicalSpace P] [TopologicalSpace X] [Finite J]
    {S : Set P} (hS : IsCompact S) (U : P → X → Prop) (f : J → P → X → ℝ)
    (hU : ∀ x, IsOpen {p | U p x})
    (hf : ∀ j x, Continuous (fun p => f j p x))
    (hchoose : ∀ p ∈ S, ∃ x, U p x ∧ ∀ j, f j p x ≠ 0) :
    ∃ η > 0, ∀ p ∈ S, ∃ x, U p x ∧ ∀ j, η < |f j p x| := by
  classical
  letI : Fintype J := Fintype.ofFinite J
  have hmin : ∀ p : S, ∃ x, ∃ t > 0, U p x ∧ ∀ j, t < |f j p x| := by
    intro p
    obtain ⟨x, hx, hg⟩ := hchoose p p.property
    have aux (t : Finset J) : ∃ d > 0, ∀ j ∈ t, d < |f j p x| := by
      induction t using Finset.induction_on with
      | empty => exact ⟨1, zero_lt_one, by simp⟩
      | @insert j t hj ih =>
        obtain ⟨d, hd, hdt⟩ := ih
        refine ⟨min d (|f j p x| / 2), lt_min hd (half_pos (abs_pos.mpr (hg j))), ?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact (min_le_right ..).trans_lt (half_lt_self (abs_pos.mpr (hg i)))
        · exact (min_le_left ..).trans_lt (hdt i hi)
    obtain ⟨d, hd, hdt⟩ := aux Finset.univ
    exact ⟨x, d, hd, hx, fun i => hdt i (Finset.mem_univ _)⟩
  choose x t ht hx htx using hmin
  let V (p : S) : Set P := {q | U q (x p)} ∩ ⋂ j : J, {q | t p < |f j q (x p)|}
  have hV (p : S) : IsOpen (V p) := (hU _).inter
    (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (hf j (x p)).abs)
  have hcover : S ⊆ ⋃ p : S, V p := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hx ⟨p, hp⟩, mem_iInter.mpr (htx ⟨p, hp⟩)⟩
  obtain ⟨T, hT⟩ := hS.elim_finite_subcover V hV hcover
  have hlow (A : Finset S) : ∃ η > 0, ∀ p ∈ A, η ≤ t p := by
    induction A using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert a A ha ih =>
      obtain ⟨η, hη, hηA⟩ := ih
      refine ⟨min η (t a), lt_min hη (ht a), fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hηA b hb)
  obtain ⟨η, hη, hηT⟩ := hlow T
  refine ⟨η, hη, fun p hp => ?_⟩
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (hT hp)
  exact ⟨x q, hpq.1, fun j => (hηT q hq).trans_lt (mem_iInter.mp hpq.2 j)⟩

private theorem exists_margins_by_arity
    {P X J : Type*} [TopologicalSpace P] [TopologicalSpace X] [BaireSpace X] [Finite J]
    {V : Set X} (hV : IsOpen V) (hVne : V.Nonempty)
    (f : ℕ → J → P → X → ℝ)
    (hf : ∀ n j, Continuous (Function.uncurry (f n j)))
    (Q : ∀ n : ℕ, (Fin n → ℝ) → Set P)
    (hQ : ∀ n t, IsCompact (Q n t))
    (hrestrict : ∀ n (s : Fin (n + 1) → ℝ), Q (n + 1) s ⊆ Q n (s ∘ Fin.castSucc))
    (havoid : ∀ n (s : Fin n → ℝ), (∀ i, 0 < s i) → ∀ p ∈ Q n s, ∀ j,
      interior {x | f n j p x = 0} = ∅) :
    ∀ n : ℕ, ∃ t : Fin n → ℝ, (∀ i, 0 < t i) ∧
      ∀ p ∈ Q n t, ∃ x ∈ V, ∀ i : Fin n, ∀ j, 2 * t i < |f i j p x| := by
  classical
  letI : Fintype J := Fintype.ofFinite J
  intro n
  induction n with
  | zero => exact ⟨Fin.elim0, (fun i => i.elim0), fun _ _ => ⟨hVne.choose, hVne.choose_spec, fun i => i.elim0⟩⟩
  | succ n ih =>
    obtain ⟨t, ht, hav⟩ := ih
    let U (p : P) (x : X) := x ∈ V ∧ ∀ i : Fin n, ∀ j, 2 * t i < |f i j p x|
    have hu : ∀ x, IsOpen {p | U p x} := by
      intro x
      have heq : {p | U p x} =
          (if x ∈ V then univ else ∅) ∩ ⋂ i : Fin n, ⋂ j : J, {p | 2 * t i < |f i j p x|} := by
        ext p
        by_cases hx : x ∈ V <;> simp [hx, U]
      rw [heq]
      have ho : IsOpen (if x ∈ V then (univ : Set P) else ∅) := by split <;> simp
      refine ho.inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_lt continuous_const ((hf i j).comp (continuous_id.prodMk continuous_const)).abs)
    have hfield (p : P) : IsOpen {x | U p x} := by
      have heq : {x | U p x} = V ∩ ⋂ i : Fin n, ⋂ j : J, {x | 2 * t i < |f i j p x|} := by
        ext x
        simp [U]
      rw [heq]
      exact hV.inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_lt continuous_const ((hf i j).comp (continuous_const.prodMk continuous_id)).abs)
    have hchoose (p : P) (hp : p ∈ Q n t) : ∃ x, U p x ∧ ∀ j, f n j p x ≠ 0 := by
      let O (j : J) : Set X := {x | f n j p x = 0}ᶜ
      have hopen (j : J) : IsOpen (O j) :=
        (isClosed_singleton.preimage ((hf n j).comp
          (continuous_const.prodMk continuous_id))).isOpen_compl
      have hdense (j : J) : Dense (O j) := interior_eq_empty_iff_dense_compl.mp (havoid n t ht p hp j)
      obtain ⟨x, hx, hxj⟩ := (dense_iInter_of_isOpen hopen hdense).inter_open_nonempty
        {x | U p x} (hfield p) (hav p hp)
      exact ⟨x, hx, fun j => mem_iInter.mp hxj j⟩
    obtain ⟨η, hη, hηx⟩ := uniform_margin_with_open_constraints (hQ n t) U (f n) hu
      (fun j x => (hf n j).comp (continuous_id.prodMk continuous_const)) hchoose
    let s : Fin (n + 1) → ℝ := Fin.snoc t (η / 2)
    have hst : s ∘ Fin.castSucc = t := by funext i; simp [s]
    refine ⟨s, ?_, fun p hp => ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [s] using half_pos hη
      · simpa [s] using ht j
    · have hp' := hrestrict n s hp
      rw [hst] at hp'
      obtain ⟨x, hx, hnew⟩ := hηx p hp'
      refine ⟨x, hx.1, fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
      · intro j
        simp only [s, Fin.snoc_last, Fin.val_last, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        exact hnew j
      · simpa [s] using hx.2 j


section
variable {I X : Type*} [DecidableEq I]

private theorem finite_local_insertion
    (T : Finset I) (V : I → Set X)
    (A : Finset I → Prop)
    (good : ∀ s : Finset I, (s → X) → Prop)
    (x₀ : I → X)
    (hstep : ∀ S ⊆ T, ∀ j ∈ T, j ∉ S → ∀ x : I → X,
      (∀ i ∈ S, x i ∈ V i) →
      (∀ s ⊆ S, A s → good s (fun i => x i)) →
      ∃ z ∈ V j, ∀ s ⊆ insert j S, j ∈ s → A s →
        good s (fun i => Function.update x j z i))
    (hempty : A ∅ → good ∅ (fun i => x₀ i)) :
    ∃ x : I → X, (∀ i ∈ T, x i ∈ V i) ∧
      ∀ s ⊆ T, A s → good s (fun i => x i) := by
  classical
  have h (S : Finset I) (hST : S ⊆ T) :
      ∃ x : I → X, (∀ i ∈ S, x i ∈ V i) ∧
        ∀ s ⊆ S, A s → good s (fun i => x i) := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨x₀, by simp, ?_⟩
      intro s hs
      have he : s = ∅ := Finset.subset_empty.mp hs
      subst s
      exact hempty
    | @insert j S hj ih =>
      have hS : S ⊆ T := (Finset.subset_insert j S).trans hST
      have hjT := hST (Finset.mem_insert_self j S)
      obtain ⟨x, hx, hg⟩ := ih hS
      obtain ⟨z, hz, hp⟩ := hstep S hS j hjT hj x hx hg
      refine ⟨Function.update x j z, ?_, fun s hs ha => ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simpa only [Function.update_self] using hz
        · have hne : i ≠ j := fun he => hj (he ▸ hi)
          rw [Function.update_of_ne hne]
          exact hx i hi
      · by_cases hjs : j ∈ s
        · exact hp s hs hjs ha
        · have hsub : s ⊆ S := fun i hi => (Finset.mem_insert.mp (hs hi)).resolve_left
            (fun e => hjs (e ▸ hi))
          have he : (fun i : s => Function.update x j z i) = (fun i : s => x i) := by
            funext i
            have hne : i.val ≠ j := fun e => hjs (e ▸ i.property)
            exact Function.update_of_ne hne _ _
          rw [he]
          exact hg s hsub ha
  exact h T Subset.rfl

end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

private theorem distanceGram_ne_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Option ι → E) :
    (distanceGram (fun i j => dist (p i) (p j) ^ 2)).det ≠ 0 ↔ AffineIndependent ℝ p := by
  rw [distanceGram_sqDist, Matrix.det_gram_ne_zero_iff_linearIndependent]
  convert (affineIndependent_option_iff (p := fun i => p (some i)) (x := p none)).symm using 2
  funext i
  cases i <;> rfl

private theorem liftedDistanceGram_ne_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Option ι → E) :
    (liftedDistanceGram (fun i j => dist (p i) (p j) ^ 2)).det ≠ 0 ↔
      AffineIndependent ℝ (paraboloidLift ∘ p) := by
  rw [liftedDistanceGram_sqDist]
  simpa only [paraboloidLift, dist_eq_norm] using gram_paraboloid_anchor_ne_zero_iff p

private theorem interior_affineSubspace_eq_empty (A : AffineSubspace ℝ E) (hA : A ≠ ⊤) :
    interior (A : Set E) = ∅ := by
  by_contra! h
  obtain ⟨x, hx⟩ := h
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hxA : x ∈ A := hb (Metric.mem_ball_self hr)
  have htop : A.direction = ⊤ := by
    apply top_unique
    intro v _
    let t := r / (2 * (‖v‖ + 1))
    have ht : 0 < t := by dsimp [t]; positivity
    have hy : x + t • v ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht]
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [mul_nonneg hr.le (norm_nonneg v)]
    have hv := A.vsub_mem_direction (hb hy) hxA
    change x + t • v - x ∈ A.direction at hv
    rw [add_sub_cancel_left] at hv
    simpa [← mul_smul, inv_mul_cancel₀ ht.ne'] using A.direction.smul_mem t⁻¹ hv
  exact hA ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x, hxA⟩).mp htop)

private theorem affineIndependent_paraboloid_of_affineIndependent {I : Type*} {p : I → E}
    (hp : AffineIndependent ℝ p) : AffineIndependent ℝ (paraboloidLift ∘ p) := by
  let P : WithLp 2 (E × ℝ) →ᵃ[ℝ] E :=
    ((LinearMap.fst ℝ E ℝ).comp (WithLp.linearEquiv 2 ℝ (E × ℝ)).toLinearMap).toAffineMap
  exact (show AffineIndependent ℝ (P ∘ paraboloidLift ∘ p) from hp).of_comp P

private noncomputable def plainMargin {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Option ι → E) : ℝ :=
  (distanceGram (fun i j => dist (p i) (p j) ^ 2)).det

private noncomputable def liftMargin {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Option ι → E) : ℝ :=
  (liftedDistanceGram (fun i j => dist (p i) (p j) ^ 2)).det

private noncomputable def extendMargin {n k : ℕ} (q : Option (Option (Fin k)) → E) : ℝ :=
  if k < n then plainMargin q else liftMargin q

private theorem continuous_plainMargin {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (plainMargin (ι := ι) (E := E)) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  unfold distanceGram
  fun_prop

private theorem continuous_liftMargin {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (liftMargin (ι := ι) (E := E)) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  unfold liftedDistanceGram distanceGram
  fun_prop

private theorem continuous_extendMargin {n k : ℕ} :
    Continuous (extendMargin (E := E) (n := n) (k := k)) := by
  unfold extendMargin
  split
  · exact continuous_plainMargin
  · exact continuous_liftMargin

private theorem interior_zero_extendMargin {n k : ℕ} (hdim : Module.finrank ℝ E = n) (hk : k ≤ n)
    (p : Option (Fin k) → E) (hp : AffineIndependent ℝ p)
    (e : Equiv.Perm (Option (Option (Fin k)))) :
    interior {x : E | extendMargin (n := n) (fun i => (e i).elim x p) = 0} = ∅ := by
  unfold extendMargin
  split
  · rename_i h
    have ha := interior_zero_det_gram_of_avoids_affineSpans
      (l := id) (p := p) (fun A hA => interior_affineSubspace_eq_empty A hA) hp
      (by simpa [hdim] using Nat.succ_le_of_lt h)
    apply Set.eq_empty_of_subset_empty
    rw [← ha]
    apply interior_mono
    intro x hx
    by_contra hn
    apply (distanceGram_ne_zero_iff _).mpr _ hx
    exact (affineIndependent_equiv e).mpr (affineIndependent_option_iff.mpr
      (Matrix.det_gram_ne_zero_iff_linearIndependent.mp hn))
  · have hd : Module.finrank ℝ (WithLp 2 (E × ℝ)) = n + 1 := by
      rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, Module.finrank_prod, hdim]
      simp
    have ha := interior_zero_det_gram_of_avoids_affineSpans
      (l := paraboloidLift) (p := p) interior_preimage_paraboloidLift_eq_empty
      (affineIndependent_paraboloid_of_affineIndependent hp)
      (by simpa [hd] using Nat.succ_le_succ hk)
    apply Set.eq_empty_of_subset_empty
    rw [← ha]
    apply interior_mono
    intro x hx
    by_contra hn
    apply (liftedDistanceGram_ne_zero_iff _).mpr _ hx
    have hi := affineIndependent_option_iff.mpr
      (Matrix.det_gram_ne_zero_iff_linearIndependent.mp hn)
    let q : Option (Option (Fin k)) → WithLp 2 (E × ℝ) :=
      fun i => paraboloidLift (i.elim x p)
    change AffineIndependent ℝ (q ∘ e)
    apply (affineIndependent_equiv e).mpr
    have heq : q = fun i => i.elim (paraboloidLift x) (paraboloidLift ∘ p) := by
      funext i
      cases i <;> rfl
    rw [heq]
    exact hi

end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

set_option maxHeartbeats 800000 in
private theorem uniform_extensionMargins {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (J : Type*) [Finite J] (L : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ t : Fin (n + 1) → ℝ, (∀ k, 0 < t k) ∧
      ∀ (p : (k : Fin (n + 1)) → J → Option (Fin k.val) → E)
        (active : Fin (n + 1) → J → Prop),
        (∀ k j i, ‖p k j i‖ ≤ L) →
        (∀ (i : Fin (n + 1)) (k : Fin (n + 1)) j,
          k.val = i.val + 1 → active k j → t i / 2 ≤ |plainMargin (p k j)|) →
        ∃ x : E, ‖x‖ < r ∧
          ∀ (k : Fin (n + 1)) j, active k j →
            ∀ e : Equiv.Perm (Option (Option (Fin k.val))),
              2 * t k < |extendMargin (n := n) (fun i => (e i).elim x (p k j))| := by
  classical
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let I := Fin (n + 1)
  let P := (k : I) → J → ℝ × (Option (Fin k.val) → E)
  let Perm := (k : I) → Equiv.Perm (Option (Option (Fin k.val)))
  let C : Set P := Set.pi univ fun k => Set.pi univ fun _ =>
    ({0, 1} : Set ℝ) ×ˢ Set.pi univ fun _ : Option (Fin k.val) => Metric.closedBall 0 L
  have hC : IsCompact C := isCompact_univ_pi fun k => isCompact_univ_pi fun _ =>
    ((finite_singleton (1 : ℝ)).insert 0).isCompact.prod
      (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  let Q (m : ℕ) (s : Fin m → ℝ) : Set P := C ∩ ⋂ i : Fin m, ⋂ k : I, ⋂ j : J,
    {p | k.val ≠ i.val + 1 ∨ (p k j).1 = 0 ∨ s i / 2 ≤ |plainMargin (p k j).2|}
  have hev (k : I) (j : J) : Continuous (fun p : P => p k j) :=
    (continuous_apply j).comp (continuous_apply k)
  have hQ (m : ℕ) (s : Fin m → ℝ) : IsCompact (Q m s) := by
    apply hC.inter_right
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro k
    apply isClosed_iInter
    intro j
    exact (isClosed_const).union ((isClosed_eq (hev k j).fst continuous_const).union
      (isClosed_le continuous_const (continuous_plainMargin.comp (hev k j).snd).abs))
  have hrest (m : ℕ) (s : Fin (m + 1) → ℝ) : Q (m + 1) s ⊆ Q m (s ∘ Fin.castSucc) := by
    intro p hp
    refine ⟨hp.1, ?_⟩
    have h := hp.2
    simp only [mem_iInter, mem_setOf_eq] at h ⊢
    exact fun i => h i.castSucc
  let f (m : ℕ) (j : J × Perm) (p : P) (x : E) : ℝ :=
    if hm : m < n + 1 then
      let k : I := ⟨m, hm⟩
      (1 - (p k j.1).1) + (p k j.1).1 *
        extendMargin (n := n) (fun i => (j.2 k i).elim x (p k j.1).2)
    else 1
  have hf (m : ℕ) (j : J × Perm) : Continuous (uncurry (f m j)) := by
    unfold Function.uncurry f
    split
    · rename_i hm
      let k : I := ⟨m, hm⟩
      have htag : Continuous (fun z : P × E => (z.1 k j.1).1) :=
        (hev k j.1).fst.comp continuous_fst
      apply (continuous_const.sub htag).add
      apply htag.mul
      apply continuous_extendMargin.comp
      apply continuous_pi
      intro i
      change Continuous (fun z : P × E => (j.2 k i).elim z.2 (z.1 k j.1).2)
      cases h : j.2 k i with
      | none => simpa only [h, Option.elim_none] using (continuous_snd : Continuous (Prod.snd : P × E → E))
      | some a =>
        simp only [h, Option.elim_some]
        have H : Continuous (fun z : P × E => (z.1 k j.1).2 a) :=
          (continuous_apply a).comp ((hev k j.1).snd.comp
            (continuous_fst : Continuous (Prod.fst : P × E → P)))
        exact H
    · exact continuous_const
  have havoid (m : ℕ) (s : Fin m → ℝ) (hs : ∀ i, 0 < s i) (p : P) (hp : p ∈ Q m s)
      (j : J × Perm) : interior {x | f m j p x = 0} = ∅ := by
    by_cases hm : m < n + 1
    · let k : I := ⟨m, hm⟩
      have hC : p ∈ C := hp.1
      have h01 : (p k j.1).1 = 0 ∨ (p k j.1).1 = 1 := by
        have h := (Set.mem_pi.mp (Set.mem_pi.mp hC k (mem_univ _)) j.1 (mem_univ _)).1
        simpa using h
      have heq : f m j p = fun x => (1 - (p k j.1).1) + (p k j.1).1 *
          extendMargin (n := n) (fun i => (j.2 k i).elim x (p k j.1).2) := by
        funext x
        exact dif_pos hm
      rw [heq]
      rcases h01 with h0 | h1
      · simp [h0]
      · have hi : AffineIndependent ℝ (p k j.1).2 := by
          cases m with
          | zero =>
            have hsub : Subsingleton (Option (Fin k.val)) := by
              change Subsingleton (Option (Fin 0))
              infer_instance
            letI := hsub
            exact affineIndependent_of_subsingleton ℝ _
          | succ m =>
            have h := hp.2
            simp only [mem_iInter, mem_setOf_eq] at h
            have hb : s ⟨m, Nat.lt_succ_self m⟩ / 2 ≤ |plainMargin (p k j.1).2| := by
              simpa [k, h1] using h ⟨m, Nat.lt_succ_self m⟩ k j.1
            exact (distanceGram_ne_zero_iff _).mp (abs_pos.mp ((half_pos (hs _)).trans_le hb))
        have h := interior_zero_extendMargin hdim (show k.val ≤ n from Nat.le_of_lt_succ hm)
          (p k j.1).2 hi (j.2 k)
        simpa only [h1, sub_self, one_mul, zero_add] using h
    · simp only [f, dif_neg hm]
      simp
  obtain ⟨t, ht, hselect⟩ := exists_margins_by_arity
    (Metric.isOpen_ball (x := (0 : E)) (ε := r)) ⟨0, Metric.mem_ball_self hr⟩
    f hf Q hQ hrest havoid (n + 1)
  refine ⟨t, ht, fun p active hp ha => ?_⟩
  let data : P := fun k j => (if active k j then 1 else 0, p k j)
  have hdata : data ∈ Q (n + 1) t := by
    refine ⟨?_, ?_⟩
    · apply Set.mem_pi.mpr
      intro k _
      apply Set.mem_pi.mpr
      intro j _
      refine ⟨by by_cases h : active k j <;> simp [data, h], ?_⟩
      exact Set.mem_pi.mpr fun i _ => by simpa [data, Metric.mem_closedBall, dist_zero_right] using hp k j i
    · simp only [mem_iInter, mem_setOf_eq]
      intro i k j
      by_cases hk : k.val = i.val + 1
      · by_cases hj : active k j
        · exact Or.inr (Or.inr (ha i k j hk hj))
        · exact Or.inr (Or.inl (if_neg hj))
      · exact Or.inl hk
  obtain ⟨x, hx, hval⟩ := hselect data hdata
  refine ⟨x, by simpa [Metric.mem_ball, dist_zero_right] using hx, ?_⟩
  intro k j hj e
  let e' : Perm := fun i => if h : i = k then h ▸ e else Equiv.refl _
  have he' : e' k = e := by simp [e']
  have hv := hval k (j, e')
  simpa only [f, dif_pos k.isLt, data, if_pos hj, sub_self, one_mul, zero_add, he'] using hv

end

section
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

private theorem plainMargin_optionCongr {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) (p : Option κ → E) :
    plainMargin (p ∘ Equiv.optionCongr e) = plainMargin p := by
  unfold plainMargin
  rw [← Matrix.det_reindex_self e.symm (distanceGram _)]
  rfl

private theorem det_uniform_distortion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : (ι → ι → ℝ) → ℝ) (hH : Continuous H) (B : ℝ)
    {t : ℝ} (ht : 0 < t) :
    ∃ η > 0, ∀ (D D' : ι → ι → ℝ),
      (∀ i j, |D i j| ≤ B) → (∀ i j, |D' i j| ≤ B) →
      (∀ i j, |D i j - D' i j| < η) →
      |H D - H D'| < t := by
  have hc : IsCompact {D : ι → ι → ℝ | ∀ i j, |D i j| ≤ B} := by
    rw [show {D : ι → ι → ℝ | ∀ i j, |D i j| ≤ B} =
      Set.pi univ (fun _ => Set.pi univ (fun _ => Metric.closedBall (0 : ℝ) B)) by
      ext D
      simp [Set.mem_pi, Metric.mem_closedBall, Real.dist_eq]]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨η, hη, hdist⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hH.continuousOn) t ht
  refine ⟨η, hη, fun D D' hD hD' hd => ?_⟩
  have hdd : dist D D' < η := by
    change dist (fun i j => D i j) (fun i j => D' i j) < η
    rw [dist_pi_lt_iff hη]
    intro i
    rw [dist_pi_lt_iff hη]
    intro j
    simpa [Real.dist_eq] using hd i j
  exact Real.dist_eq (H D) (H D') ▸ hdist D hD D' hD' hdd

private theorem extendMargin_uniform_distortion {n k : ℕ} (B : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ η > 0, ∀ (p : Option (Option (Fin k)) → E) (q : Option (Option (Fin k)) → G),
      (∀ i j, dist (p i) (p j) ^ 2 ≤ B) → (∀ i j, dist (q i) (q j) ^ 2 ≤ B) →
      (∀ i j, |dist (p i) (p j) ^ 2 - dist (q i) (q j) ^ 2| < η) →
      |extendMargin (n := n) p - extendMargin (n := n) q| < t := by
  classical
  let H (D : Option (Option (Fin k)) → Option (Option (Fin k)) → ℝ) :=
    if k < n then (distanceGram D).det else (liftedDistanceGram D).det
  have hH : Continuous H := by
    unfold H
    split
    · apply Continuous.matrix_det
      apply continuous_matrix
      intro i j
      unfold distanceGram
      fun_prop
    · apply Continuous.matrix_det
      apply continuous_matrix
      intro i j
      unfold liftedDistanceGram distanceGram
      fun_prop
  obtain ⟨η, hη, hs⟩ := det_uniform_distortion H hH B ht
  refine ⟨η, hη, fun p q hp hq hh => ?_⟩
  exact hs (fun i j => dist (p i) (p j) ^ 2) (fun i j => dist (q i) (q j) ^ 2)
    (fun i j => (abs_of_nonneg (sq_nonneg _)).trans_le (hp i j))
    (fun i j => (abs_of_nonneg (sq_nonneg _)).trans_le (hq i j)) hh

end

private theorem uniform_card_separated_closedBall
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (R : ℝ) :
    ∃ B : ℕ, ∀ (x : E) (δ : ℝ), 0 < δ → ∀ s : Finset E,
      (∀ a ∈ s, dist a x ≤ R * δ) →
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → δ ≤ dist a b) → s.card ≤ B := by
  classical
  obtain ⟨T, _, hTf, hT⟩ := (isCompact_closedBall (0 : E) R).finite_cover_balls
    (show 0 < (1 : ℝ) / 3 by norm_num)
  refine ⟨hTf.toFinset.card, ?_⟩
  intro x δ hδ s hs hsep
  let w (a : E) := δ⁻¹ • (a - x)
  have hnorm (a b : E) : dist (w a) (w b) = dist a b / δ := by
    dsimp [w]
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)]
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right, div_eq_inv_mul]
  have hw (a : E) (ha : a ∈ s) : w a ∈ Metric.closedBall 0 R := by
    have hx : w x = 0 := by simp [w]
    rw [Metric.mem_closedBall, ← hx, hnorm, div_le_iff₀ hδ]
    exact hs a ha
  have hchoice (a : s) : ∃ q ∈ hTf.toFinset, w a ∈ Metric.ball q ((1 : ℝ) / 3) := by
    obtain ⟨q, hq, hqa⟩ := mem_iUnion₂.mp (hT (hw a a.property))
    exact ⟨q, by simpa using hq, hqa⟩
  choose f hf hclose using hchoice
  refine Finset.card_le_card_of_injective (f := fun a => ⟨f a, hf a⟩) ?_
  intro a b hab
  apply Subtype.ext
  by_contra hn
  have hdist : 1 ≤ dist (w a) (w b) := by
    rw [hnorm, le_div_iff₀ hδ, one_mul]
    exact hsep a a.property b b.property hn
  have hfab : f a = f b := congrArg Subtype.val hab
  have ha := Metric.mem_ball.mp (hclose a)
  have hb := Metric.mem_ball.mp (hclose b)
  have htriangle := dist_triangle (w a) (f a) (w b)
  have hba : dist (f a) (w b) < (1 : ℝ) / 3 := by
    rw [hfab, dist_comm]
    exact hb
  linarith only [ha, hba, htriangle, hdist]


section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [ProperSpace F]

private def LocalGramMargin {n : ℕ} (t : Fin (n + 1) → ℝ) (L δ : ℝ)
    (s : Finset F) (w : s → F) : Prop :=
  ∀ (k : Fin (n + 1)) (q : Option (Option (Fin k.val)) ↪ s),
    (∀ i j, dist (q i).val (q j).val ≤ L * δ) →
    t k ≤ |extendMargin (n := n) (fun i => δ⁻¹ • w (q i))|

private theorem norm_scaled_sub {δ : ℝ} (hδ : 0 < δ) (x y : F) :
    ‖δ⁻¹ • (x - y)‖ = dist x y / δ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ), dist_eq_norm, div_eq_inv_mul]

private theorem dist_scaled {δ : ℝ} (hδ : 0 < δ) (x y : F) :
    dist (δ⁻¹ • x) (δ⁻¹ • y) = dist x y / δ := by
  rw [dist_eq_norm, ← smul_sub, norm_scaled_sub hδ]

set_option maxHeartbeats 3000000 in
private theorem exists_localGramMargin_perturbation {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ t : Fin (n + 1) → ℝ, (∀ k, 0 < t k) ∧ ∃ η > 0,
      (∀ (k : Fin (n + 1)) (p : Option (Option (Fin k.val)) → E)
          (q : Option (Option (Fin k.val)) → F),
        (∀ i j, dist (p i) (p j) ^ 2 ≤ (2 * (L + 1)) ^ 2) →
        (∀ i j, dist (q i) (q j) ^ 2 ≤ (2 * (L + 1)) ^ 2) →
        (∀ i j, |dist (p i) (p j) ^ 2 - dist (q i) (q j) ^ 2| < η) →
        |extendMargin (n := n) p - extendMargin (n := n) q| < t k / 2) ∧
      ∀ {δ : ℝ}, 0 < δ → ∀ (S : Set F) (T : Finset F),
      (T : Set F) ⊆ S →
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → δ ≤ dist a b) →
      (∀ a ∈ T, ∃ P : F → E,
        (∀ z ∈ S ∩ Metric.closedBall a ((L + 1) * δ), ‖P z‖ ≤ L + 1) ∧
        (∀ x : E, ‖x‖ < 1 / 8 → ∃ z ∈ S, dist z a < δ / 4 ∧ P z = x) ∧
        (∀ z ∈ S ∩ Metric.closedBall a ((L + 1) * δ),
          ∀ w ∈ S ∩ Metric.closedBall a ((L + 1) * δ),
            dist (P z) (P w) ≤ dist z w / δ ∧
            |dist (P z) (P w) ^ 2 - (dist z w / δ) ^ 2| < η)) →
      ∃ x : F → F, (∀ a ∈ T, x a ∈ S ∧ dist (x a) a < δ / 4) ∧
        LocalGramMargin t L δ T (fun a => x a) := by
  classical
  obtain ⟨B, hB⟩ := uniform_card_separated_closedBall F L
  let I := Fin (n + 1)
  let J := (k : I) → Option (Fin k.val) → Fin B
  obtain ⟨t, ht, hselect⟩ := uniform_extensionMargins hdim J (L + 1)
    (show (0 : ℝ) < 1 / 8 by norm_num)
  have hdistort (k : I) := extendMargin_uniform_distortion (E := E) (G := F)
    (n := n) (k := k.val) ((2 * (L + 1)) ^ 2) (half_pos (ht k))
  choose η hη hdist using hdistort
  obtain ⟨ε, hε, hεη⟩ : ∃ ε > 0, ∀ k, ε ≤ η k := by
    suffices h : ∀ U : Finset I, ∃ ε > 0, ∀ k ∈ U, ε ≤ η k by
      obtain ⟨ε, he, h⟩ := h Finset.univ
      exact ⟨ε, he, fun k => h k (Finset.mem_univ _)⟩
    intro U
    induction U using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert k U hk ih =>
      obtain ⟨ε, he, h⟩ := ih
      refine ⟨min ε (η k), lt_min he (hη k), fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h i hi)
  refine ⟨t, ht, ε, hε, (fun k p q hp hq hh =>
    hdist k p q hp hq (fun i j => (hh i j).trans_le (hεη k))),
    fun {δ} hδ S T hST hsep hcharts => ?_⟩
  let V (a : F) := S ∩ Metric.ball a (δ / 4)
  suffices H : ∃ x : F → F, (∀ i ∈ T, x i ∈ V i) ∧
      ∀ s ⊆ T, True → LocalGramMargin t L δ s (fun i => x i) by
    obtain ⟨x, hx, hg⟩ := H
    exact ⟨x, hx, hg T Subset.rfl trivial⟩
  refine finite_local_insertion T V (fun _ => True) (LocalGramMargin t L δ) id ?_ ?_
  · intro A hAT a haT haA x hx hgood
    obtain ⟨P, hPbound, hPinv, hPdist⟩ := hcharts a haT
    let W := T.filter fun b => dist b a ≤ L * δ
    have hWcard : W.card ≤ B :=
      hB a δ hδ W (fun b hb => (Finset.mem_filter.mp hb).2)
        (fun b hb c hc => hsep b (Finset.mem_filter.mp hb).1 c (Finset.mem_filter.mp hc).1)
    have haW : a ∈ W := Finset.mem_filter.mpr ⟨haT, by simp [mul_nonneg hL hδ.le]⟩
    letI : Nonempty W := ⟨⟨a, haW⟩⟩
    let pack : W ↪ Fin B := (Fintype.equivFin W).toEmbedding.trans
      (Fin.castLEEmb (by simpa using hWcard))
    let get (k : I) (j : J) (i : Option (Fin k.val)) : F := (invFun pack (j k i)).val
    let y (b : F) := if b ∈ A then x b else b
    have hy (b : W) : y b.val ∈ S ∩ Metric.closedBall a ((L + 1) * δ) := by
      have hb := Finset.mem_filter.mp b.property
      by_cases h : b.val ∈ A
      · have hh := hx b.val h
        refine ⟨by simpa [y, h] using hh.1, ?_⟩
        simp only [y, if_pos h, Metric.mem_closedBall]
        exact (dist_triangle (x b.val) b.val a).trans (by linarith [Metric.mem_ball.mp hh.2, hb.2])
      · refine ⟨by simpa [y, h] using hST hb.1, ?_⟩
        simp only [y, if_neg h, Metric.mem_closedBall]
        linarith [hb.2]
    have htransfer (k : I) (z : Option (Option (Fin k.val)) → F)
        (hz : ∀ i, z i ∈ S ∩ Metric.closedBall a ((L + 1) * δ)) :
        |extendMargin (n := n) (P ∘ z) -
          extendMargin (n := n) (fun i => δ⁻¹ • z i)| < t k / 2 := by
      have hb (i j) : dist (z i) (z j) / δ ≤ 2 * (L + 1) := by
        rw [div_le_iff₀ hδ]
        have h := dist_triangle (z i) a (z j)
        rw [dist_comm a (z j)] at h
        linarith [Metric.mem_closedBall.mp (hz i).2, Metric.mem_closedBall.mp (hz j).2]
      refine hdist k _ _ (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
      · exact pow_le_pow_left₀ dist_nonneg
          ((hPdist _ (hz i) _ (hz j)).1.trans (hb i j)) 2
      · rw [dist_scaled hδ]
        exact pow_le_pow_left₀ (div_nonneg dist_nonneg hδ.le) (hb i j) 2
      · rw [dist_scaled hδ]
        exact ((hPdist _ (hz i) _ (hz j)).2).trans_le (hεη k)
    let p (k : I) (j : J) : Option (Fin k.val) → E := fun i => P (y (get k j i))
    let active (k : I) (j : J) := Injective (get k j) ∧ (∀ i, get k j i ∈ A) ∧
      ∀ i l, dist (get k j i) (get k j l) ≤ L * δ
    have hp (k : I) (j : J) (i : Option (Fin k.val)) : ‖p k j i‖ ≤ L + 1 :=
      hPbound _ (hy (invFun pack (j k i)))
    have hbase (i k : I) (j : J) (hki : k.val = i.val + 1) (hh : active k j) :
        t i / 2 ≤ |plainMargin (p k j)| := by
      let e₀ : Fin k.val ≃ Option (Fin i.val) :=
        (finCongr hki).trans (finSuccEquiv i.val)
      let e := Equiv.optionCongr e₀
      let q : Option (Option (Fin i.val)) ↪ A :=
        ⟨fun m => ⟨get k j (e.symm m), hh.2.1 _⟩,
          fun u v h => e.symm.injective (hh.1 (congrArg (Subtype.val : A → F) h))⟩
      have hi : i.val < n := by omega
      have hA := hgood A Subset.rfl trivial i q (fun u v => hh.2.2 _ _)
      let z (m : Option (Option (Fin i.val))) := y (get k j (e.symm m))
      have hz (m) : z m ∈ S ∩ Metric.closedBall a ((L + 1) * δ) :=
        hy (invFun pack (j k (e.symm m)))
      have hz' (m) : z m = x (q m) := by
        change y (get k j (e.symm m)) = x (get k j (e.symm m))
        exact if_pos (hh.2.1 _)
      have he : plainMargin (P ∘ z) = plainMargin (p k j) :=
        plainMargin_optionCongr e₀.symm (p k j)
      have hD : |plainMargin (P ∘ z) - plainMargin (fun m => δ⁻¹ • x (q m))| < t i / 2 := by
        simpa only [extendMargin, if_pos hi, hz'] using htransfer i z hz
      rw [he] at hD
      have hM : t i ≤ |plainMargin (fun m => δ⁻¹ • x (q m))| := by
        simpa only [extendMargin, if_pos hi] using hA
      have hd := abs_sub_abs_le_abs_sub (plainMargin (fun m => δ⁻¹ • x (q m))) (plainMargin (p k j))
      rw [abs_sub_comm] at hd
      linarith
    obtain ⟨b, hb, hchoice⟩ := hselect p active hp hbase
    obtain ⟨z, hzS, hzdist, hzP⟩ := hPinv b hb
    refine ⟨z, ⟨hzS, hzdist⟩, fun s hs has _ k q hq => ?_⟩
    by_cases harange : ∃ i, (q i).val = a
    · obtain ⟨m, hm⟩ := harange
      let e : Equiv.Perm (Option (Option (Fin k.val))) := Equiv.swap none m
      have he0 : e none = m := Equiv.swap_apply_left _ _
      have hes (i : Option (Fin k.val)) : (q (e (some i))).val ≠ a := by
        intro he
        have hh := e.injective (q.injective (Subtype.ext (he.trans hm.symm) |>.trans
          (congrArg q he0).symm))
        exact Option.some_ne_none _ hh
      let w (i : Option (Fin k.val)) : W := ⟨(q (e (some i))).val, Finset.mem_filter.mpr
        ⟨hAT ((Finset.mem_insert.mp (hs (q _).property)).resolve_left (hes i)),
          hm ▸ hq (e (some i)) m⟩⟩
      let j : J := fun l => if h : l = k then h ▸ (fun i => pack (w i)) else fun _ => pack ⟨a, haW⟩
      have hj (i) : get k j i = (w i).val := by
        simp only [get, j, dif_pos rfl]
        exact congrArg Subtype.val (leftInverse_invFun pack.injective (w i))
      have hact : active k j := by
        refine ⟨fun i l h => ?_, fun i => ?_, fun i l => ?_⟩
        · simp only [hj, w] at h
          exact Option.some_injective _ (e.injective (q.injective (Subtype.ext h)))
        · rw [hj]
          exact (Finset.mem_insert.mp (hs (q (e (some i))).property)).resolve_left (hes i)
        · simpa only [hj, w] using hq (e (some i)) (e (some l))
      let Z (i : Option (Option (Fin k.val))) := Function.update x a z (q i)
      have hZ (i) : Z i ∈ S ∩ Metric.closedBall a ((L + 1) * δ) := by
        have hwi : (q i).val ∈ W :=
          Finset.mem_filter.mpr ⟨(Finset.insert_subset_iff.mpr ⟨haT, hAT⟩) (hs (q i).property),
            hm ▸ hq i m⟩
        by_cases hqa : (q i).val = a
        · have hzz : Z i = z := by simp [Z, hqa]
          rw [hzz]
          refine ⟨hzS, Metric.mem_closedBall.mpr ?_⟩
          linarith [mul_nonneg hL hδ.le]
        · have hh := (Finset.mem_insert.mp (hs (q i).property)).resolve_left hqa
          simpa only [y, if_pos hh, Z, Function.update_of_ne hqa] using hy ⟨_, hwi⟩
      have heZ (i) : (e i).elim b (p k j) = P (Z i) := by
        obtain ⟨l, rfl⟩ := e.symm.surjective i
        rw [e.apply_symm_apply]
        have hsym : e.symm = e := Equiv.symm_swap _ _
        rw [hsym]
        cases l with
        | none =>
          change b = P (Z (e none))
          rw [he0]
          change b = P (Function.update x a z (q m).val)
          rw [hm, Function.update_self]
          exact hzP.symm
        | some l =>
          have hh := hact.2.1 l
          change P (y (get k j l)) = P (Z (e (some l)))
          rw [show y (get k j l) = x (get k j l) from if_pos hh, hj]
          change P (x (q (e (some l)))) = _
          rw [show Z (e (some l)) = x (q (e (some l))) from
            Function.update_of_ne (hes l) _ _]
      have hvalid := hchoice k j hact e
      simp only [heZ] at hvalid
      change 2 * t k < |extendMargin (n := n) (P ∘ Z)| at hvalid
      have hD := htransfer k Z hZ
      have habs := abs_sub_abs_le_abs_sub (extendMargin (n := n) (P ∘ Z))
        (extendMargin (n := n) (fun i => δ⁻¹ • Z i))
      change t k ≤ |extendMargin (n := n) (fun i => δ⁻¹ • Z i)|
      linarith only [habs, hD, hvalid, ht k]
    · let q' : Option (Option (Fin k.val)) ↪ A := ⟨fun i => ⟨(q i).val,
        (Finset.mem_insert.mp (hs (q i).property)).resolve_left (fun he => harange ⟨i, he⟩)⟩,
          fun i l he => q.injective (Subtype.ext (congrArg (Subtype.val : A → F) he))⟩
      have h := hgood A Subset.rfl trivial k q' hq
      have hE (i) : Function.update x a z (q i) = x (q' i) :=
        Function.update_of_ne (fun he => harange ⟨i, he⟩) _ _
      simpa only [hE] using h
  · intro _ k q _
    exact (Finset.notMem_empty (q none).val (q none).property).elim

end

end

private theorem exists_finite_separated_cover {X : Type*} [MetricSpace X] {S : Set X}
    (hS : IsCompact S) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ t : Finset X, (t : Set X) ⊆ S ∧ Metric.IsSeparated (2 * ε) (t : Set X) ∧
      Metric.IsCover (2 * ε) S (t : Set X) := by
  classical
  obtain ⟨T, _, hTf, hT⟩ := hS.finite_cover_balls (show 0 < (ε : ℝ) by exact_mod_cast hε)
  have hcover : Metric.IsCover ε S T := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hT hx)
    refine ⟨y, hy, ?_⟩
    change edist x y ≤ (ε : ℝ≥0∞)
    rw [edist_dist]
    exact_mod_cast (Metric.mem_ball.mp hxy).le
  have hI := (Metric.packingNumber_two_mul_le_externalCoveringNumber ε S).trans
    hcover.externalCoveringNumber_le_encard
  have htop := ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hTf) hI
  let C := Metric.maximalSeparatedSet (2 * ε) S
  have hCf : C.Finite := by
    apply Set.encard_ne_top_iff.mp
    rw [Metric.encard_maximalSeparatedSet htop]
    exact htop
  refine ⟨hCf.toFinset, ?_⟩
  rw [hCf.coe_toFinset]
  exact ⟨Metric.maximalSeparatedSet_subset, Metric.isSeparated_maximalSeparatedSet,
    Metric.isCover_maximalSeparatedSet htop⟩


section
open Matrix Function
open scoped RealInnerProductSpace

section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E]

private noncomputable def sphereResidual
    (D : Option ι → Option ι → ℝ) (r : Option ι → ℝ) : ℝ :=
  r none - ∑ i, ((r none + D (some i) none - r (some i)) / 2) *
    ((distanceGram D)⁻¹ *ᵥ fun j => D (some j) none) i

private theorem sphereResidual_eq_dist_sq_sub
    (p : Option ι → E) (hcard : Fintype.card ι = Module.finrank ℝ E)
    (hdet : (distanceGram (fun i j => dist (p i) (p j) ^ 2)).det ≠ 0) :
    ∃ u : E, (∀ i, dist (p i) u ^ 2 = dist (p none) u ^ 2) ∧
      ∀ x, sphereResidual (fun i j => dist (p i) (p j) ^ 2) (fun i => dist x (p i) ^ 2) =
        dist x u ^ 2 - dist (p none) u ^ 2 := by
  classical
  let D (i j : Option ι) := dist (p i) (p j) ^ 2
  let v (i : ι) := p (some i) - p none
  let b (i : ι) := D (some i) none
  let G := distanceGram D
  let c := G⁻¹ *ᵥ b
  let w : E := ∑ i, c i • v i
  let u := p none + (2⁻¹ : ℝ) • w
  have hG : G = Matrix.gram ℝ v := distanceGram_sqDist p
  have hGc : G *ᵥ c = b := by
    change G *ᵥ (G⁻¹ *ᵥ b) = b
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have huv : ∀ x : E, dist x u ^ 2 - dist (p none) u ^ 2 =
      dist x (p none) ^ 2 - ⟪x - p none, w⟫ := by
    intro x
    have h₁ : x - u = (x - p none) - (2⁻¹ : ℝ) • w := by dsimp [u]; abel
    have h₂ : p none - u = -((2⁻¹ : ℝ) • w) := by dsimp [u]; abel
    rw [dist_eq_norm x u, dist_eq_norm (p none) u, dist_eq_norm x (p none),
      h₁, h₂, norm_neg, norm_sub_sq_real, real_inner_smul_right]
    ring
  refine ⟨u, ?_, ?_⟩
  · intro i
    cases i with
    | none => rfl
    | some i =>
      apply sub_eq_zero.mp
      rw [huv]
      have hi := congrFun hGc i
      rw [Matrix.mulVec, dotProduct] at hi
      have hinner : ⟪p (some i) - p none, w⟫ = b i := by
        rw [← hi]
        change inner ℝ (p (some i) - p none) (∑ j, c j • v j) = _
        rw [inner_sum]
        simp only [hG]
        simp only [Matrix.gram_apply, real_inner_smul_right, v]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hinner]
      exact sub_self _
  · intro x
    rw [huv]
    unfold sphereResidual
    apply congrArg (fun t : ℝ => dist x (p none) ^ 2 - t)
    change _ = inner ℝ (x - p none) (∑ j, c j • v j)
    rw [inner_sum]
    simp only [sphereResidual, D, b, c, G, v, real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ => by rw [anchored_inner_eq]; ring

end

section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E]

private def withProbe (p : Option ι → E) (x : E) : Option (Option ι) → E
  | none => p none
  | some none => x
  | some (some i) => p (some i)

private theorem sphereResidual_dist_ne_zero
    (p : Option ι → E) (x : E) (hcard : Fintype.card ι = Module.finrank ℝ E)
    (hdet : (distanceGram (fun i j => dist (p i) (p j) ^ 2)).det ≠ 0)
    (hlift : (liftedDistanceGram (fun i j =>
      dist (withProbe p x i) (withProbe p x j) ^ 2)).det ≠ 0) :
    sphereResidual (fun i j => dist (p i) (p j) ^ 2) (fun i => dist x (p i) ^ 2) ≠ 0 := by
  obtain ⟨u, hu, hres⟩ := sphereResidual_eq_dist_sq_sub p hcard hdet
  rw [hres]
  intro hx
  let q := withProbe p x
  let lift (w : E) := WithLp.toLp 2 (w, (2 : ℝ) * inner ℝ w (u - p none))
  let L : E →ₗ[ℝ] WithLp 2 (E × ℝ) :=
    { toFun := lift
      map_add' := by
        intro x y
        apply (WithLp.linearEquiv 2 ℝ (E × ℝ)).injective
        exact Prod.ext rfl (by simp [lift, inner_add_left, mul_add])
      map_smul' := by
        intro c x
        apply (WithLp.linearEquiv 2 ℝ (E × ℝ)).injective
        apply Prod.ext
        · rfl
        · change 2 * inner ℝ (c • x) (u - p none) = c * (2 * inner ℝ x (u - p none))
          rw [real_inner_smul_left]
          ring }
  let w (i : Option ι) := WithLp.toLp 2 (q (some i) - q none, dist (q (some i)) (q none) ^ 2)
  have hv (y : E) (hy : dist y u ^ 2 = dist (p none) u ^ 2) :
      dist y (p none) ^ 2 = 2 * inner ℝ (y - p none) (u - p none) := by
    simp only [dist_eq_norm] at hy ⊢
    have h := norm_sub_sq_real (y - p none) (u - p none)
    rw [sub_sub_sub_cancel_right, hy, norm_sub_rev u (p none)] at h
    linarith only [h]
  have hw : ∀ i, w i = L (q (some i) - q none) := by
    intro i
    cases i with
    | none =>
      have heq := hv x (sub_eq_zero.mp hx)
      change WithLp.toLp 2 (x - p none, dist x (p none) ^ 2) = _
      rw [heq]
      rfl
    | some i =>
      have heq := hv (p (some i)) (hu (some i))
      change WithLp.toLp 2 (p (some i) - p none, dist (p (some i)) (p none) ^ 2) = _
      rw [heq]
      rfl
  have hwI : LinearIndependent ℝ w :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mp (liftedDistanceGram_sqDist q ▸ hlift)
  have hsub : ∀ i, w i ∈ LinearMap.range L := fun i => ⟨_, (hw i).symm⟩
  have hwI' : LinearIndependent ℝ (fun i => (⟨w i, hsub i⟩ : LinearMap.range L)) :=
    LinearIndependent.of_comp (LinearMap.range L).subtype hwI
  have hle := hwI'.fintype_card_le_finrank
  rw [Fintype.card_option] at hle
  have hrange := LinearMap.finrank_range_le L
  omega

private theorem sphere_center_unique (p : Option ι → E)
    (hcard : Fintype.card ι = Module.finrank ℝ E)
    (hdet : (distanceGram (fun i j => dist (p i) (p j) ^ 2)).det ≠ 0)
    {u v : E} (hu : ∀ i, dist (p i) u ^ 2 = dist (p none) u ^ 2)
    (hv : ∀ i, dist (p i) v ^ 2 = dist (p none) v ^ 2) :
    u = v := by
  have hI : LinearIndependent ℝ (fun i : ι => p (some i) - p none) := by
    apply Matrix.det_gram_ne_zero_iff_linearIndependent.mp
    rwa [← distanceGram_sqDist p]
  have htop := hI.span_eq_top_of_card_eq_finrank' hcard
  have hlin (y w : E) (h : dist y w ^ 2 = dist (p none) w ^ 2) :
      ‖y - p none‖ ^ 2 = 2 * inner ℝ (y - p none) (w - p none) := by
    rw [dist_eq_norm, dist_eq_norm] at h
    have H := norm_sub_sq_real (y - p none) (w - p none)
    rw [sub_sub_sub_cancel_right, h, norm_sub_rev w (p none)] at H
    linarith only [H]
  let A := innerSL ℝ (u - v)
  have hzero (i : ι) : A (p (some i) - p none) = 0 := by
    have h₁ := hlin (p (some i)) u (hu (some i))
    have h₂ := hlin (p (some i)) v (hv (some i))
    have h : u - v = (u - p none) - (v - p none) := by abel
    change inner ℝ (u - v) (p (some i) - p none) = 0
    rw [h, inner_sub_left, real_inner_comm (p (some i) - p none) (u - p none),
      real_inner_comm (p (some i) - p none) (v - p none)]
    linarith only [h₁, h₂]
  have hker : Submodule.span ℝ (range (fun i : ι => p (some i) - p none)) ≤
      LinearMap.ker A.toLinearMap := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hzero i)
  have hz : A (u - v) = 0 := hker (show u - v ∈
      Submodule.span ℝ (range (fun i : ι => p (some i) - p none)) from htop.symm ▸ Submodule.mem_top)
  change inner ℝ (u - v) (u - v) = 0 at hz
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

private theorem full_sphere_iff_residual_pos
    (p : Option ι → E) (X : Set E) (hcard : Fintype.card ι = Module.finrank ℝ E)
    (hdet : (distanceGram (fun i j => dist (p i) (p j) ^ 2)).det ≠ 0) :
    (∃ u : E, (∀ i, dist (p i) u ^ 2 = dist (p none) u ^ 2) ∧
        ∀ x ∈ X, dist (p none) u ^ 2 < dist x u ^ 2) ↔
      ∀ x ∈ X, 0 < sphereResidual (fun i j => dist (p i) (p j) ^ 2)
        (fun i => dist x (p i) ^ 2) := by
  obtain ⟨u, hu, hres⟩ := sphereResidual_eq_dist_sq_sub p hcard hdet
  simp only [hres, sub_pos]
  constructor
  · rintro ⟨v, hv, h⟩
    rwa [sphere_center_unique p hcard hdet hv hu] at h
  · exact fun h => ⟨u, hu, h⟩

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem continuous_distanceEval (i j : Option ι) :
    Continuous (fun D : Option ι → Option ι → ℝ => D i j) :=
  (continuous_apply j).comp (continuous_apply i)

private theorem continuous_distanceGram :
    Continuous (distanceGram : (Option ι → Option ι → ℝ) → Matrix ι ι ℝ) :=
  continuous_matrix fun i j =>
    (((continuous_distanceEval (some i) none).add (continuous_distanceEval (some j) none)).sub
      (continuous_distanceEval (some i) (some j))).div_const 2

private theorem continuous_liftedDistanceGram :
    Continuous (liftedDistanceGram : (Option ι → Option ι → ℝ) → Matrix ι ι ℝ) := by
  apply continuous_matrix
  intro i j
  exact (((continuous_apply j).comp (continuous_apply i)).comp continuous_distanceGram).add
    ((continuous_distanceEval (some i) none).mul (continuous_distanceEval (some j) none))

private theorem continuousAt_sphereResidual
    {D : Option ι → Option ι → ℝ} {r : Option ι → ℝ}
    (hdet : (distanceGram D).det ≠ 0) :
    ContinuousAt (Function.uncurry (sphereResidual (ι := ι))) (D, r) := by
  have hInv : ContinuousAt (fun D : Option ι → Option ι → ℝ => (distanceGram D)⁻¹) D := by
    have h : ContinuousAt (Ring.inverse : ℝ → ℝ) (distanceGram D).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet
    exact (continuousAt_matrix_inv (distanceGram D) h).comp_of_eq
      continuous_distanceGram.continuousAt rfl
  have hD (i j : Option ι) : Continuous (fun t :
      (Option ι → Option ι → ℝ) × (Option ι → ℝ) => t.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  have hr (i : Option ι) : Continuous (fun t :
      (Option ι → Option ι → ℝ) × (Option ι → ℝ) => t.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hc (i : ι) : ContinuousAt (fun t :
      (Option ι → Option ι → ℝ) × (Option ι → ℝ) =>
        ((distanceGram t.1)⁻¹ *ᵥ fun j => t.1 (some j) none) i) (D, r) := by
    apply tendsto_finsetSum Finset.univ
    intro j _
    have hfst : ContinuousAt (Prod.fst :
      (Option ι → Option ι → ℝ) × (Option ι → ℝ) → (Option ι → Option ι → ℝ)) (D, r) :=
      continuous_fst.continuousAt
    exact (((continuous_apply j).comp (continuous_apply i)).continuousAt.comp_of_eq
      (hInv.comp_of_eq hfst rfl) rfl).mul (hD _ _).continuousAt
  apply (hr _).continuousAt.sub
  apply tendsto_finsetSum Finset.univ
  intro i _
  exact ((((hr none).add (hD (some i) none)).sub (hr (some i))).div_const 2).continuousAt.mul
    (hc i)

private theorem uniform_margin_preserves_sphere_sign
    {S : Set ((Option ι → Option ι → ℝ) × (Option ι → ℝ))} (hS : IsCompact S)
    (hreg : ∀ a ∈ S, (distanceGram a.1).det ≠ 0 ∧ sphereResidual a.1 a.2 ≠ 0) :
    ∃ δ > 0, ∀ a ∈ S, ∀ b, dist b a < δ →
      (distanceGram b.1).det ≠ 0 ∧ (0 < sphereResidual b.1 b.2 ↔ 0 < sphereResidual a.1 a.2) := by
  let A (p : (Option ι → Option ι → ℝ) × (Option ι → ℝ)) := 0 < sphereResidual p.1 p.2
  let Q (p : (Option ι → Option ι → ℝ) × (Option ι → ℝ)) := (distanceGram p.1).det ≠ 0
  let U (a : S) := interior {p | Q p ∧ (A p ↔ A a)}
  have hU (a : S) : a.val ∈ U a := by
    obtain ⟨hdet, hgap⟩ := hreg a a.property
    have hD : ∀ᶠ p in 𝓝 (a : _), Q p :=
      (continuous_distanceGram.matrix_det.comp continuous_fst).continuousAt
        (isClosed_singleton.isOpen_compl.mem_nhds hdet)
    apply mem_interior_iff_mem_nhds.mpr
    have hcont : ContinuousAt (Function.uncurry (sphereResidual (ι := ι))) a.val :=
      continuousAt_sphereResidual hdet
    obtain hneg | hpos := lt_or_gt_of_ne hgap
    · filter_upwards [hD, hcont (Iio_mem_nhds hneg)] with p hp hg
      exact ⟨hp, iff_of_false hg.not_gt hneg.not_gt⟩
    · filter_upwards [hD, hcont (Ioi_mem_nhds hpos)] with p hp hg
      exact ⟨hp, iff_of_true hg hpos⟩
  obtain ⟨δ, hδ, hcover⟩ := lebesgue_number_lemma_of_metric hS
    (fun a : S => show IsOpen (U a) from isOpen_interior)
    (fun a ha => mem_iUnion.mpr ⟨⟨a, ha⟩, hU ⟨a, ha⟩⟩)
  refine ⟨δ, hδ, fun a ha b hb => ?_⟩
  obtain ⟨c, hc⟩ := hcover a ha
  have hca := interior_subset (hc (Metric.mem_ball_self hδ))
  have hcb := interior_subset (hc hb)
  exact ⟨hcb.1, hcb.2.trans hca.2.symm⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def sqDistData (q : Option (Option ι) → E) :
    (Option ι → Option ι → ℝ) × (Option ι → ℝ) :=
  let p (i : Option ι) := i.elim (q none) (fun j => q (some (some j)))
  (fun i j => dist (p i) (p j) ^ 2, fun i => dist (q (some none)) (p i) ^ 2)

private theorem continuous_sqDistData :
    Continuous (sqDistData (ι := ι) (E := E)) := by
  have h (i : Option ι) : Continuous
      (fun q : Option (Option ι) → E => i.elim (q none) (fun j => q (some (some j)))) := by
    cases i <;> exact continuous_apply _
  refine Continuous.prodMk ?_ ?_
  · exact continuous_pi fun i => continuous_pi fun j => ((h i).dist (h j)).pow 2
  · exact continuous_pi fun i => ((continuous_apply (some none)).dist (h i)).pow 2

private theorem uniformly_stable_full_sphere_sign
    (hc : Fintype.card ι = Module.finrank ℝ E) (R margin : ℝ) (hmargin : 0 < margin) :
    ∃ δ > 0, ∀ (p : Option ι → E) (x : E),
      (∀ i, ‖p i‖ ≤ R) → ‖x‖ ≤ R →
      margin ≤ |(distanceGram (fun i j => dist (p i) (p j) ^ 2)).det| →
      margin ≤ |(liftedDistanceGram (fun i j => dist (withProbe p x i) (withProbe p x j) ^ 2)).det| →
      ∀ b, dist b (sqDistData (withProbe p x)) < δ →
        (distanceGram b.1).det ≠ 0 ∧
        (0 < sphereResidual b.1 b.2 ↔
          0 < sphereResidual (fun i j => dist (p i) (p j) ^ 2) (fun i => dist x (p i) ^ 2)) := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let A := {q : Option (Option ι) → E | ∀ i, ‖q i‖ ≤ R}
  let B := {q : Option (Option ι) → E | margin ≤ |(distanceGram (sqDistData q).1).det|}
  let C := {q : Option (Option ι) → E | margin ≤ |(liftedDistanceGram (fun i j => dist (q i) (q j) ^ 2)).det|}
  have hA : IsCompact A := by
    have heq : A = univ.pi (fun _ => Metric.closedBall (0 : E) R) := by
      ext q
      simp [A, Set.mem_pi, Metric.mem_closedBall, dist_zero_right]
    rw [heq]
    exact isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hB : IsClosed B := isClosed_le continuous_const
    ((continuous_distanceGram.comp (continuous_fst.comp continuous_sqDistData)).matrix_det.abs)
  have hC : IsClosed C := by
    apply isClosed_le continuous_const
    apply Continuous.abs
    apply Continuous.matrix_det
    exact continuous_liftedDistanceGram.comp
      (continuous_pi fun i => continuous_pi fun j => ((continuous_apply i).dist (continuous_apply j)).pow 2)
  let S := sqDistData '' ((A ∩ B) ∩ C)
  have hS : IsCompact S := ((hA.inter_right hB).inter_right hC).image continuous_sqDistData
  have hreg : ∀ a ∈ S, (distanceGram a.1).det ≠ 0 ∧ sphereResidual a.1 a.2 ≠ 0 := by
    rintro _ ⟨q, ⟨⟨hA, hB⟩, hC⟩, rfl⟩
    let p (i : Option ι) := i.elim (q none) (fun j => q (some (some j)))
    let x := q (some none)
    have hq : withProbe p x = q := by
      funext i
      rcases i with _ | (_ | _) <;> rfl
    have hd : (distanceGram (fun i j => dist (p i) (p j) ^ 2)).det ≠ 0 :=
      abs_pos.mp (hmargin.trans_le hB)
    have hl : (liftedDistanceGram (fun i j => dist (withProbe p x i) (withProbe p x j) ^ 2)).det ≠ 0 :=
      abs_pos.mp (hmargin.trans_le (hq.symm ▸ hC))
    exact ⟨hd, sphereResidual_dist_ne_zero p x hc hd hl⟩
  obtain ⟨δ, hδ, hs⟩ := uniform_margin_preserves_sphere_sign hS hreg
  refine ⟨δ, hδ, fun p x hp hx hd hl b hb => ?_⟩
  have ha : sqDistData (withProbe p x) ∈ S := by
    apply mem_image_of_mem
    refine ⟨⟨?_, ?_⟩, hl⟩
    · intro i
      rcases i with _ | (_ | i)
      · exact hp none
      · exact hx
      · exact hp (some i)
    · have H (i : Option ι) :
          i.elim (withProbe p x none) (fun j => withProbe p x (some (some j))) = p i := by
        cases i <;> rfl
      simpa only [B, mem_setOf_eq, sqDistData, H] using hd
  have H (i : Option ι) :
      i.elim (withProbe p x none) (fun j => withProbe p x (some (some j))) = p i := by
    cases i <;> rfl
  have hprobe : withProbe p x (some none) = x := rfl
  simpa only [sqDistData, H, hprobe] using hs _ ha b hb

end

section
variable {E ι J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

private theorem dist_sqDistData_lt {p q : Option ι → E} {x y : E} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ i j, |dist (withProbe p x i) (withProbe p x j) ^ 2 -
      dist (withProbe q y i) (withProbe q y j) ^ 2| < δ) :
    dist (sqDistData (withProbe q y)) (sqDistData (withProbe p x)) < δ := by
  have hswap (a b : ℝ) : dist a b = |b - a| := by rw [Real.dist_eq, abs_sub_comm]
  rw [Prod.dist_eq, max_lt_iff]
  constructor
  · rw [dist_pi_lt_iff hδ]
    intro i
    rw [dist_pi_lt_iff hδ]
    intro j
    apply (hswap _ _).trans_lt
    rcases i with _ | i <;> rcases j with _ | j
    · exact h none none
    · exact h none (some (some j))
    · exact h (some (some i)) none
    · exact h (some (some i)) (some (some j))
  · rw [dist_pi_lt_iff hδ]
    intro i
    apply (hswap _ _).trans_lt
    rcases i with _ | i
    · exact h (some none) none
    · exact h (some none) (some (some i))

private theorem uniform_empty_sphere_transfer
    (hc : Fintype.card ι = Module.finrank ℝ E) (R margin : ℝ) (hmargin : 0 < margin) :
    ∃ δ > 0, ∀ {J : Type} (p q : Option ι → E) (x y : J → E) (T : Set J),
      (∀ i, ‖p i‖ ≤ R) →
      margin ≤ |(distanceGram (fun i j => dist (p i) (p j) ^ 2)).det| →
      (distanceGram (fun i j => dist (q i) (q j) ^ 2)).det ≠ 0 →
      (∀ k ∈ T, ‖x k‖ ≤ R ∧
        margin ≤ |(liftedDistanceGram (fun i j =>
          dist (withProbe p (x k) i) (withProbe p (x k) j) ^ 2)).det| ∧
        ∀ i j, |dist (withProbe p (x k) i) (withProbe p (x k) j) ^ 2 -
          dist (withProbe q (y k) i) (withProbe q (y k) j) ^ 2| < δ) →
      ((∃ u : E, (∀ i, dist (p i) u ^ 2 = dist (p none) u ^ 2) ∧
          ∀ k ∈ T, dist (p none) u ^ 2 < dist (x k) u ^ 2) ↔
        (∃ v : E, (∀ i, dist (q i) v ^ 2 = dist (q none) v ^ 2) ∧
          ∀ k ∈ T, dist (q none) v ^ 2 < dist (y k) v ^ 2)) := by
  obtain ⟨δ, hδ, hst⟩ := uniformly_stable_full_sphere_sign hc R margin hmargin
  refine ⟨δ, hδ, fun {J} p q x y T hp hm hq h => ?_⟩
  have hd : (distanceGram (fun i j => dist (p i) (p j) ^ 2)).det ≠ 0 :=
    abs_pos.mp (hmargin.trans_le hm)
  obtain ⟨u, hu, hs⟩ := sphereResidual_eq_dist_sq_sub p hc hd
  obtain ⟨v, hv, ht⟩ := sphereResidual_eq_dist_sq_sub q hc hq
  have hpos (k : J) (hk : k ∈ T) : dist (q none) v ^ 2 < dist (y k) v ^ 2 ↔
      dist (p none) u ^ 2 < dist (x k) u ^ 2 := by
    obtain ⟨hn, hl, hg⟩ := h k hk
    have hdq := (hst p (x k) hp hn hm hl _ (dist_sqDistData_lt hδ hg)).2
    have H (i : Option ι) :
        i.elim (withProbe q (y k) none) (fun j => withProbe q (y k) (some (some j))) = q i := by
      cases i <;> rfl
    have hy : withProbe q (y k) (some none) = y k := rfl
    simpa only [sqDistData, H, hy, hs, ht, sub_pos] using hdq
  constructor
  · rintro ⟨z, hz, hzo⟩
    rw [sphere_center_unique p hc hd hz hu] at hzo
    exact ⟨v, hv, fun k hk => (hpos k hk).mpr (hzo k hk)⟩
  · rintro ⟨z, hz, hzo⟩
    rw [sphere_center_unique q hc hq hz hv] at hzo
    exact ⟨u, hu, fun k hk => (hpos k hk).mp (hzo k hk)⟩

end

private theorem convexHull_inter_of_affine_separator
    {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (s t : Finset E) (L : E →ᵃ[ℝ] ℝ)
    (hs : ∀ a ∈ s, L a ≤ 0) (ht : ∀ a ∈ t, 0 ≤ L a)
    (hst : ∀ a ∈ s, L a = 0 → a ∈ t) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) =
      convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
  have map_sum (u : Finset E) (w : E → ℝ) (hw : ∑ a ∈ u, w a = 1) :
      L (∑ a ∈ u, w a • a) = ∑ a ∈ u, w a * L a := by
    simpa only [Finset.affineCombination_eq_linear_combination _ _ _ hw, id_eq,
      Function.comp_apply, smul_eq_mul] using Finset.map_affineCombination u id w hw L
  apply Subset.antisymm
  · intro x hx
    obtain ⟨w, hwn, hws, hwx⟩ := Finset.mem_convexHull'.mp hx.1
    obtain ⟨v, hvn, hvs, hvx⟩ := Finset.mem_convexHull'.mp hx.2
    have h₁ : L x ≤ 0 := by
      rw [← hwx, map_sum _ _ hws]
      exact Finset.sum_nonpos fun a ha => mul_nonpos_of_nonneg_of_nonpos (hwn a ha) (hs a ha)
    have h₂ : 0 ≤ L x := by
      rw [← hvx, map_sum _ _ hvs]
      exact Finset.sum_nonneg fun a ha => mul_nonneg (hvn a ha) (ht a ha)
    have hz : (∑ a ∈ s, w a * L a) = 0 := by
      rw [← map_sum _ _ hws, hwx]
      exact le_antisymm h₁ h₂
    have hzero (a : E) (ha : a ∈ s) (hat : a ∉ s ∩ t) : w a = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonpos
        (fun b hb => mul_nonpos_of_nonneg_of_nonpos (hwn b hb) (hs b hb))).mp hz a ha
      exact (mul_eq_zero.mp h).resolve_right (fun hL => hat (Finset.mem_inter.mpr ⟨ha, hst a ha hL⟩))
    apply Finset.mem_convexHull'.mpr
    refine ⟨w, fun a ha => hwn a (Finset.mem_inter.mp ha).1, ?_, ?_⟩
    · rw [Finset.sum_subset Finset.inter_subset_left hzero, hws]
    · rw [Finset.sum_subset Finset.inter_subset_left (fun a ha hat => by rw [hzero a ha hat, zero_smul]), hwx]
  · exact subset_inter (convexHull_mono fun _ h => (Finset.mem_inter.mp h).1)
      (convexHull_mono fun _ h => (Finset.mem_inter.mp h).2)

private noncomputable def sphereSupport {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (center : E) (radiusSq : ℝ) : E →ᵃ[ℝ] ℝ :=
  (2 • (innerSL ℝ center).toLinearMap).toAffineMap + AffineMap.const ℝ E (radiusSq - ‖center‖ ^ 2)

private theorem sphereSupport_sub_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (center point : E) (radiusSq : ℝ) :
    sphereSupport center radiusSq point - ‖point‖ ^ 2 = radiusSq - ‖point - center‖ ^ 2 := by
  simp [sphereSupport, innerSL_apply_apply, norm_sub_sq_real, real_inner_comm point center]
  ring

/-- Full Delaunay cells with empty witness spheres meet along the convex hull of
their common vertices. Each sphere is assumed to have exactly its own vertices
among the sites on its boundary. -/
private theorem convexHull_inter_of_empty_spheres
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
    {A : Set E} {s t : Finset E} (hsA : (s : Set E) ⊆ A) (htA : (t : Set E) ⊆ A)
    {u v : E} {r q : ℝ}
    (hs : ∀ a ∈ A, r ≤ ‖a - u‖ ^ 2 ∧ (‖a - u‖ ^ 2 = r ↔ a ∈ s))
    (ht : ∀ a ∈ A, q ≤ ‖a - v‖ ^ 2 ∧ (‖a - v‖ ^ 2 = q ↔ a ∈ t)) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) =
      convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
  let L := sphereSupport v q - sphereSupport u r
  have hL (a : E) : L a = (q - ‖a - v‖ ^ 2) - (r - ‖a - u‖ ^ 2) := by
    have hu := sphereSupport_sub_norm_sq u a r
    have hv := sphereSupport_sub_norm_sq v a q
    change sphereSupport v q a - sphereSupport u r a = _
    linarith
  apply convexHull_inter_of_affine_separator s t L
  · intro a ha
    obtain ⟨_, hsu⟩ := hs a (hsA ha)
    obtain ⟨htv, _⟩ := ht a (hsA ha)
    rw [hL, hsu.mpr ha]
    linarith
  · intro a ha
    obtain ⟨hsu, _⟩ := hs a (htA ha)
    obtain ⟨_, htv⟩ := ht a (htA ha)
    rw [hL, htv.mpr ha]
    linarith
  · intro a ha haz
    obtain ⟨_, hsu⟩ := hs a (hsA ha)
    obtain ⟨_, htv⟩ := ht a (hsA ha)
    rw [hL, hsu.mpr ha] at haz
    exact htv.mp (by linarith)

open Geometry

/-- Construct the complex generated by full-dimensional cells after proving
pairwise intersection compatibility for those generating cells. -/
private def simplicialComplexOfCells {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (cells : Set (Finset E))
    (hind : ∀ s ∈ cells, AffineIndependent ℝ ((↑) : s → E))
    (hcompat : ∀ s ∈ cells, ∀ t ∈ cells,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆ convexHull ℝ (s ∩ t : Set E)) :
    SimplicialComplex ℝ E :=
  SimplicialComplex.ofErase {s | ∃ t ∈ cells, s ⊆ t}
    (by
      intro s hs
      obtain ⟨p, hp, hsp⟩ := hs
      exact (hind p hp).mono hsp)
    (fun s t hst ⟨p, hp, htp⟩ => ⟨p, hp, hst.trans htp⟩)
    (by
      intro s hs t ht x hx
      obtain ⟨p, hp, hsp⟩ := hs
      obtain ⟨q, hq, htq⟩ := ht
      have hxpq : x ∈ convexHull ℝ ((p ∩ q : Finset E) : Set E) := by
        rw [Finset.coe_inter]
        exact hcompat p hp q hq ⟨convexHull_mono hsp hx.1, convexHull_mono htq hx.2⟩
      have hxspq : x ∈ convexHull ℝ ((s ∩ (p ∩ q) : Finset E) : Set E) := by
        rw [Finset.coe_inter, (hind p hp).convexHull_inter hsp Finset.inter_subset_left]
        exact ⟨hx.1, hxpq⟩
      have hsub : s ∩ (p ∩ q) ⊆ q :=
        Finset.inter_subset_right.trans Finset.inter_subset_right
      have hxst : x ∈ convexHull ℝ (((s ∩ (p ∩ q)) ∩ t : Finset E) : Set E) := by
        rw [Finset.coe_inter, (hind q hq).convexHull_inter hsub htq]
        exact ⟨hxspq, hx.2⟩
      rw [← Finset.coe_inter]
      exact convexHull_mono (fun a ha => by
        simp only [Finset.mem_coe, Finset.mem_inter] at ha ⊢
        exact ⟨ha.1.1, ha.2⟩) hxst)

open Set Filter
open scoped Topology

private theorem finite_positive_margin {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) : ∃ ε > 0, ∀ i ∈ s, ε < a i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨ε, hε, hle⟩ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    have hi' := ha i (Finset.mem_insert_self i s)
    refine ⟨min ε (a i / 2), lt_min hε (by positivity), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (min_le_right _ _).trans_lt (by linarith)
    · exact (min_le_left _ _).trans_lt (hle j hj)

/-- The uniform avoidance step in Bowditch, Lemma 3.2. The parameter set is a compact
space of admissible configurations of previously chosen vertices. The functions
can represent determinants detecting affine dependence or cosphericity. -/
private theorem exists_uniform_perturbation {P E ι : Type*} [TopologicalSpace P]
    [TopologicalSpace E] [BaireSpace E] [Finite ι]
    (S : Set P) (hS : IsCompact S) (U : Set E) (hU : IsOpen U) (hne : U.Nonempty)
    (D : ι → P → E → ℝ) (hD : ∀ i, Continuous (Function.uncurry (D i)))
    (hzero : ∀ p ∈ S, ∀ i, interior {x | D i p x = 0} = ∅) :
    ∃ η > 0, ∀ p ∈ S, ∃ x ∈ U, ∀ i, η ≤ |D i p x| := by
  classical
  letI := Fintype.ofFinite ι
  have hpoint (p : S) : ∃ x ∈ U, ∃ ε > 0, ∀ i, ε < |D i p x| := by
    let V (i : ι) : Set E := {x | D i p x = 0}ᶜ
    have hcont (i : ι) : Continuous (D i p) :=
      (hD i).comp (continuous_const.prodMk continuous_id)
    have hd : Dense (⋂ i, V i) :=
      dense_iInter_of_isOpen
        (fun i => ((isClosed_singleton (x := (0 : ℝ))).preimage (hcont i)).isOpen_compl)
        (fun i => interior_eq_empty_iff_dense_compl.mp (hzero p p.property i))
    obtain ⟨x, hxU, hx⟩ := hd.inter_open_nonempty U hU hne
    have hx' (i : ι) : 0 < |D i p x| := by
      have hxi : x ∈ V i := mem_iInter.mp hx i
      exact abs_pos.mpr hxi
    obtain ⟨ε, hε, hbound⟩ := finite_positive_margin Finset.univ (fun i => |D i p x|)
      (fun i _ => hx' i)
    exact ⟨x, hxU, ε, hε, fun i => hbound i (Finset.mem_univ i)⟩
  choose x hx ε hε hbound using hpoint
  let V (p : S) : Set P := {q | ∀ i, ε p < |D i q (x p)|}
  have hV (p : S) : V p ∈ 𝓝 p.val := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun q : P => |D i q (x p)|) :=
      ((hD i).comp (continuous_id.prodMk continuous_const)).abs
    exact hc.continuousAt (Ioi_mem_nhds (hbound p i))
  obtain ⟨T, hT⟩ := hS.elim_nhds_subcover' (fun p hp => V ⟨p, hp⟩)
    (fun p hp => hV ⟨p, hp⟩)
  obtain ⟨η, hη, hmin⟩ := finite_positive_margin T ε (fun p _ => hε p)
  refine ⟨η, hη, fun p hp => ?_⟩
  obtain ⟨q, hq, hqp⟩ := mem_iUnion₂.mp (hT hp)
  exact ⟨x q, hx q, fun i => (hmin q hq).le.trans (hqp i).le⟩

/-- Small chart coordinate changes preserve every fixed positive margin on a
compact set of Euclidean configurations. This is the continuity step of
Bowditch, Lemma 7.2, once the charts are aligned by an isometry. -/
private theorem margin_stable_under_perturbation {E ι : Type*} [PseudoMetricSpace E] [Finite ι]
    (S : Set E) (hS : IsCompact S) (D : ι → E → ℝ) (hD : ∀ i, ContinuousOn (D i) S)
    {w : ℝ} (hw : 0 < w) :
    ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S, dist x y < δ →
      ∀ i, w ≤ |D i x| → w / 2 ≤ |D i y| := by
  classical
  letI := Fintype.ofFinite ι
  have hu (i : ι) := hS.uniformContinuousOn_of_continuous (hD i).abs
  have hlocal (i : ι) : ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S,
      dist x y < δ → dist (|D i x|) (|D i y|) < w / 2 :=
    Metric.uniformContinuousOn_iff.mp (hu i) _ (by positivity)
  choose δ hδ hbound using hlocal
  obtain ⟨δ', hδ', hsmall⟩ := finite_positive_margin Finset.univ δ (fun i _ => hδ i)
  refine ⟨δ', hδ', fun x hx y hy hxy i hi => ?_⟩
  have h := hbound i x hx y hy (hxy.trans (hsmall i (Finset.mem_univ i)))
  rw [Real.dist_eq] at h
  linarith [(abs_lt.mp h).2]

/-- A point on the lower boundary of an upward-closed convex set, above the
interior of its horizontal projection, has an affine support from below.
The cylinder hypothesis records a uniform upper bound on nearby fibers. -/
private theorem exists_affine_lower_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set (E × ℝ)} (hA : Convex ℝ A)
    (hup : ∀ (y : E) (z : ℝ), (y,z) ∈ A → ∀ w ≥ z, (y,w) ∈ A)
    {x : E} {h R r : ℝ} (hr : 0 < r)
    (hcyl : ∀ y ∈ Metric.ball x r, (y,R) ∈ A)
    (hlow : ∀ z : ℝ, (x,z) ∈ A → h ≤ z) :
    ∃ L : E →ᵃ[ℝ] ℝ, L x = h ∧ ∀ p ∈ A, L p.1 ≤ p.2 := by
  have hbound : (x,h) ∉ interior A := by
    intro hi
    let V := (fun z : ℝ => (x,z)) ⁻¹' interior A
    have hv : IsOpen V := isOpen_interior.preimage (continuous_const.prodMk continuous_id)
    have hsub : V ⊆ Ici h := fun z hz => hlow z (interior_subset hz)
    have hmem : h ∈ interior (Ici h) := interior_maximal hsub hv hi
    simpa [interior_Ici] using hmem
  have hxi : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have hAint : (interior A).Nonempty := by
    have hsub : Metric.ball x r ×ˢ Ioi R ⊆ A :=
      fun p hp => hup _ _ (hcyl _ hp.1) _ hp.2.le
    refine ⟨(x, R + 1), interior_maximal hsub (Metric.isOpen_ball.prod isOpen_Ioi) ?_⟩
    exact ⟨hxi, by simp⟩
  obtain ⟨f, hf, hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point hA hbound hAint
  let g : E →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let a : ℝ := f (0,1)
  have heval (y : E) (z : ℝ) : f (y,z) = g y + z * a := by
    have hsplit : (y,z) = (y,0) + z • ((0,1) : E × ℝ) := by simp
    nth_rw 1 [hsplit]
    rw [map_add, map_smul]
    rfl
  have heval_max (y : E) (z : ℝ) (hy : (y,z) ∈ A) :
      g y + z * a ≤ g x + h * a := by
    simpa only [heval] using hmax (y,z) hy
  have hapos : a ≤ 0 := by
    by_contra! ha
    have hz : R ≤ max R h + 1 := by linarith [le_max_left R h]
    have hh : h < max R h + 1 := lt_add_of_le_of_pos (le_max_right ..) (by norm_num)
    have hh' := mul_lt_mul_of_pos_right hh ha
    linarith [heval_max x _ (hup x R (hcyl x hxi) _ hz)]
  have haneg : a < 0 := by
    refine lt_of_le_of_ne hapos (fun ha => ?_)
    have hg : g ≠ 0 := by
      intro hg
      apply hf
      apply ContinuousLinearMap.ext
      rintro ⟨y,z⟩
      change f (y,z) = 0
      simp [heval, hg, ha]
    have hsub : g '' Metric.ball x r ⊆ Iic (g x) := by
      rintro _ ⟨y, hy, rfl⟩
      simpa [ha] using heval_max y R (hcyl y hy)
    have hm : g x ∈ interior (Iic (g x)) :=
      interior_maximal hsub (g.isOpenMap_of_ne_zero hg _ Metric.isOpen_ball) ⟨x, hxi, rfl⟩
    simpa [interior_Iic] using hm
  let L : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E (h + g x / a) - (a⁻¹ • g.toLinearMap).toAffineMap
  have hL (y : E) : L y = h + (g x - g y) / a := by
    simp [L, div_eq_mul_inv, sub_mul, mul_comm]
    ring
  refine ⟨L, by simp [hL], ?_⟩
  rintro ⟨y,z⟩ hz
  change L y ≤ z
  rw [hL]
  have hh : (g x - g y) / a ≤ z - h :=
    (div_le_iff_of_neg haneg).mpr (by nlinarith [heval_max y z hz])
  linarith

/-- Interior points of the projection of a finite lifted polytope admit a
finite lower-hull supporting plane. The support is attained by a lift above
the specified point. -/
private theorem exists_affine_lift_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset E) (F : E → ℝ) {x : E} (hx : x ∈ interior (convexHull ℝ (S : Set E))) :
    ∃ (L : E →ᵃ[ℝ] ℝ), (∀ y ∈ S, L y ≤ F y) ∧
      (x, L x) ∈ convexHull ℝ ((fun y => (y, F y)) '' (S : Set E)) := by
  let lift (y : E) := (y, F y)
  let B := convexHull ℝ (lift '' (S : Set E))
  have hB : IsCompact B := (S.finite_toSet.image lift).isCompact_convexHull (𝕜 := ℝ)
  have hBproj : Prod.fst '' B = convexHull ℝ (S : Set E) := by
    change (LinearMap.fst ℝ E ℝ).toAffineMap '' convexHull ℝ (lift '' (S : Set E)) = _
    rw [AffineMap.image_convexHull, image_image]
    simp [lift, Function.comp_def]
  have hxc : x ∈ convexHull ℝ (S : Set E) := interior_subset hx
  obtain ⟨p, hp, hpx⟩ := hBproj.symm ▸ hxc
  obtain ⟨pmax, hpmax, hmax⟩ := hB.exists_isMaxOn ⟨p, hp⟩ continuous_snd.continuousOn
  have hslice : IsCompact (B ∩ Prod.fst ⁻¹' ({x} : Set E)) :=
    hB.inter_right (isClosed_singleton.preimage continuous_fst)
  obtain ⟨pmin, hpmin, hmin⟩ :=
    hslice.exists_isMinOn ⟨p, hp, hpx⟩ continuous_snd.continuousOn
  have hminx : pmin.1 = x := hpmin.2
  let A : Set (E × ℝ) := {p | ∃ t ≤ p.2, (p.1,t) ∈ B}
  have hA : Convex ℝ A := by
    intro p hp q hq a b ha hb hab
    obtain ⟨u, hup, hu⟩ := hp
    obtain ⟨v, hvq, hv⟩ := hq
    refine ⟨a * u + b * v, ?_, ?_⟩
    · exact add_le_add (mul_le_mul_of_nonneg_left hup ha) (mul_le_mul_of_nonneg_left hvq hb)
    · exact (convex_convexHull _ _) hu hv ha hb hab
  obtain ⟨r, hr, hrx⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hcyl (y : E) (hy : y ∈ Metric.ball x r) : (y, pmax.2) ∈ A := by
    obtain ⟨q, hq, hqy⟩ := hBproj.symm ▸ hrx hy
    refine ⟨q.2, hmax hq, ?_⟩
    simpa only [← hqy, Prod.mk.eta] using hq
  have hlow (z : ℝ) (hz : (x,z) ∈ A) : pmin.2 ≤ z := by
    obtain ⟨t, ht, hxt⟩ := hz
    exact (hmin (show (x,t) ∈ B ∩ Prod.fst ⁻¹' {x} from ⟨hxt, rfl⟩)).trans ht
  obtain ⟨L, hLx, hL⟩ := exists_affine_lower_support hA
    (fun y z ⟨t, ht, hb⟩ w hw => ⟨t, ht.trans hw, hb⟩) hr hcyl hlow
  refine ⟨L, fun y hy => hL (lift y) ⟨F y, le_rfl, subset_convexHull ℝ _ ⟨y, hy, rfl⟩⟩, ?_⟩
  have hpair : (x, L x) = pmin := Prod.ext hminx.symm hLx
  exact hpair ▸ hpmin.1

open scoped InnerProductSpace

private theorem exists_sphere_of_affine_support
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E →ᵃ[ℝ] ℝ) :
    ∃ u : E, ∃ r : ℝ, ∀ y : E, L y - ‖y‖ ^ 2 = r - ‖y - u‖ ^ 2 := by
  let d : E →L[ℝ] ℝ := ⟨L.linear, L.linear.continuous_of_finiteDimensional⟩
  let u := (InnerProductSpace.toDual ℝ E).symm ((1 / 2 : ℝ) • d)
  refine ⟨u, L 0 + ‖u‖ ^ 2, fun y => ?_⟩
  have hy : ⟪u, y⟫_ℝ = (1 / 2 : ℝ) * L.linear y :=
    InnerProductSpace.toDual_symm_apply
  have hL : L y = L.linear y + L 0 := congrFun L.decomp y
  rw [norm_sub_sq_real, real_inner_comm u y, hy, hL]
  ring

private theorem mem_convexHull_filter_of_affine_nonneg
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Finset E) (L : E →ᵃ[ℝ] ℝ) [DecidablePred (fun y => L y = 0)]
    (hL : ∀ y ∈ S, 0 ≤ L y) {x : E}
    (hx : x ∈ convexHull ℝ (S : Set E)) (h0 : L x = 0) :
    x ∈ convexHull ℝ ((S.filter (fun y => L y = 0) : Finset E) : Set E) := by
  obtain ⟨w, hwn, hws, hwx⟩ := Finset.mem_convexHull'.mp hx
  have hsum : ∑ a ∈ S, w a * L a = L x := by
    rw [← hwx]
    symm
    simpa only [Finset.affineCombination_eq_linear_combination _ _ _ hws, id_eq,
      Function.comp_apply, smul_eq_mul] using Finset.map_affineCombination S id w hws L
  have hzero (a : E) (ha : a ∈ S) (hat : a ∉ S.filter (fun y => L y = 0)) : w a = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b hb => mul_nonneg (hwn b hb) (hL b hb))).mp (hsum.trans h0) a ha
    exact (mul_eq_zero.mp h).resolve_right (fun eq => hat (Finset.mem_filter.mpr ⟨ha, eq⟩))
  apply Finset.mem_convexHull'.mpr
  refine ⟨w, fun a ha => hwn a (Finset.mem_filter.mp ha).1, ?_, ?_⟩
  · rw [Finset.sum_subset (Finset.filter_subset _ _) hzero, hws]
  · rw [Finset.sum_subset (Finset.filter_subset _ _) (fun a ha hat => by rw [hzero a ha hat, zero_smul]), hwx]

private theorem mem_convexHull_affine_lift_support
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset E) (F : E → ℝ) {x : E}
    (hx : x ∈ interior (convexHull ℝ (S : Set E))) :
    ∃ L : E →ᵃ[ℝ] ℝ, (∀ y ∈ S, L y ≤ F y) ∧
      x ∈ convexHull ℝ {y ∈ (S : Set E) | L y = F y} := by
  classical
  obtain ⟨L, hL, hxL⟩ := exists_affine_lift_support S F hx
  let lift (y : E) := (y, F y)
  let T := S.image lift
  let projAff := (LinearMap.fst ℝ E ℝ).toAffineMap
  let A := (LinearMap.snd ℝ E ℝ).toAffineMap - L.comp projAff
  have hT : ∀ p ∈ T, 0 ≤ A p := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
    exact sub_nonneg.mpr (hL y hy)
  have hx' : (x, L x) ∈ convexHull ℝ (T : Set (E × ℝ)) := by
    rwa [Finset.coe_image]
  have h0 : A (x, L x) = 0 := sub_self _
  have hf := mem_convexHull_filter_of_affine_nonneg T A hT hx' h0
  refine ⟨L, hL, ?_⟩
  have hproj : projAff '' ((T.filter (fun p => A p = 0) : Finset (E × ℝ)) : Set (E × ℝ)) =
      {y ∈ (S : Set E) | L y = F y} := by
    ext y
    simp only [mem_image, mem_setOf_eq, Finset.mem_coe, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨hpT, hp⟩, heq⟩
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hpT
      change z = y at heq
      subst z
      exact ⟨hz, (sub_eq_zero.mp hp).symm⟩
    · rintro ⟨hy, h⟩
      exact ⟨lift y, ⟨Finset.mem_image.mpr ⟨y, hy, rfl⟩, sub_eq_zero.mpr h.symm⟩, rfl⟩
  rw [← hproj, ← AffineMap.image_convexHull]
  exact ⟨(x, L x), hf, rfl⟩

private def IsEmptySphereCell
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S s : Finset E) : Prop :=
  s.Nonempty ∧ s ⊆ S ∧ ∃ u : E, ∃ r : ℝ,
    ∀ a ∈ S, r ≤ ‖a - u‖ ^ 2 ∧ (‖a - u‖ ^ 2 = r ↔ a ∈ s)

private theorem mem_emptySphereCell_of_mem_interior
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Finset E) {x : E} (hx : x ∈ interior (convexHull ℝ (S : Set E))) :
    ∃ s : Finset E, IsEmptySphereCell S s ∧ x ∈ convexHull ℝ (s : Set E) := by
  classical
  obtain ⟨L, hL, hxL⟩ := mem_convexHull_affine_lift_support S (fun y => ‖y‖ ^ 2) hx
  obtain ⟨u, r, hu⟩ := exists_sphere_of_affine_support L
  let s := S.filter (fun y => L y = ‖y‖ ^ 2)
  have hxs : x ∈ convexHull ℝ (s : Set E) := by
    simpa only [s, Finset.coe_filter, Finset.mem_coe] using hxL
  refine ⟨s, ⟨?_, Finset.filter_subset _ _, u, r, ?_⟩, hxs⟩
  · by_contra! hs
    simp [hs] at hxs
  · intro a ha
    refine ⟨?_, ?_⟩
    · linarith [hL a ha, hu a]
    · rw [Finset.mem_filter, and_iff_right ha]
      constructor <;> intro heq <;> linarith [hu a]

private theorem exists_finite_delaunay_complex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Finset E) (hS : (interior (convexHull ℝ (S : Set E))).Nonempty)
    (hgen : ∀ s : Finset E, IsEmptySphereCell S s → AffineIndependent ℝ ((↑) : s → E)) :
    ∃ K : SimplicialComplex ℝ E, K.space = convexHull ℝ (S : Set E) ∧ K.faces.Finite ∧
      (∀ s ∈ K.faces, ∃ t, IsEmptySphereCell S t ∧ s ⊆ t) := by
  classical
  let K := simplicialComplexOfCells {s | IsEmptySphereCell S s} hgen (by
    intro s hs t ht
    obtain ⟨-, hsS, u, r, hu⟩ := hs
    obtain ⟨-, htS, v, q, hv⟩ := ht
    rw [← Finset.coe_inter, convexHull_inter_of_empty_spheres
      (show (s : Set E) ⊆ (S : Set E) from hsS)
      (show (t : Set E) ⊆ (S : Set E) from htS) hu hv])
  have hface (s : Finset E) : s ∈ K.faces ↔
      s.Nonempty ∧ ∃ t, IsEmptySphereCell S t ∧ s ⊆ t := by
    change (∃ t, IsEmptySphereCell S t ∧ s ⊆ t) ∧ s ≠ ∅ ↔ _
    rw [Finset.nonempty_iff_ne_empty, and_comm]
  have hfin : K.faces.Finite := by
    apply (S.powerset.finite_toSet).subset
    intro s hs
    obtain ⟨-, t, ht, hst⟩ := (hface s).mp hs
    exact Finset.mem_powerset.mpr (hst.trans ht.2.1)
  refine ⟨K, Subset.antisymm ?_ ?_, hfin, fun s hs => ((hface s).mp hs).2⟩
  · intro x hx
    obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨-, t, ht, hst⟩ := (hface s).mp hs
    exact convexHull_mono (hst.trans ht.2.1) hx
  · have hcover : interior (convexHull ℝ (S : Set E)) ⊆ K.space := by
      intro x hx
      obtain ⟨s, hs, hxs⟩ := mem_emptySphereCell_of_mem_interior S hx
      exact SimplicialComplex.mem_space_iff.mpr ⟨s, (hface s).mpr ⟨hs.1, s, hs, Subset.rfl⟩, hxs⟩
    have hclosed : IsClosed K.space := by
      rw [SimplicialComplex.space]
      exact hfin.isClosed_biUnion fun s _ => (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    have hclosure := closure_mono hcover
    rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hS,
      hclosed.closure_eq] at hclosure
    exact subset_closure.trans hclosure

private theorem emptySphereCell_radius_lt_of_dense
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S s : Finset E} {x u : E} {r ε : ℝ} (hε : 0 < ε)
    (hdense : ∀ y ∈ Metric.closedBall x (2 * ε), ∃ a ∈ S, dist y a < ε)
    (hs : s.Nonempty) (hsS : s ⊆ S)
    (hu : ∀ a ∈ S, r ≤ ‖a - u‖ ^ 2 ∧ (‖a - u‖ ^ 2 = r ↔ a ∈ s))
    (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∃ ρ < ε, dist x u ≤ ρ ∧ ∀ a ∈ s, dist a u = ρ := by
  obtain ⟨b, hb⟩ := hs
  let ρ := dist b u
  have hρ : 0 ≤ ρ := dist_nonneg
  have hρr : ρ ^ 2 = r := by
    simpa only [ρ, dist_eq_norm] using (hu b (hsS hb)).2.mpr hb
  have hall (a : E) (ha : a ∈ S) : ρ ≤ dist a u := by
    have hd := (hu a ha).1
    rw [← dist_eq_norm, ← hρr] at hd
    nlinarith [dist_nonneg (x := a) (y := u)]
  have hsphere (a : E) (ha : a ∈ s) : dist a u = ρ := by
    have hd := (hu a (hsS ha)).2.mpr ha
    rw [← dist_eq_norm, ← hρr] at hd
    nlinarith [dist_nonneg (x := a) (y := u), hall a (hsS ha)]
  have hxu : dist x u ≤ ρ :=
    convexHull_min (fun a ha => (hsphere a ha).le) (convex_closedBall u ρ) hx
  have hcu : u ∈ Metric.closedBall x (2 * ε) := by
    rw [Metric.mem_closedBall, dist_comm u x]
    by_contra! hfar
    have hd : 0 < dist x u := by linarith
    let t := (2 * ε) / dist x u
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
    have ht1 : t ≤ 1 := (div_le_one hd).mpr hfar.le
    have htd : t * dist x u = 2 * ε := div_mul_cancel₀ _ hd.ne'
    let y := AffineMap.lineMap x u t
    have hy : y ∈ Metric.closedBall x (2 * ε) := by
      rw [Metric.mem_closedBall, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht0, htd]
    have hyu : dist y u = dist x u - 2 * ε := by
      rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1),
        sub_mul, one_mul, htd]
    obtain ⟨a, ha, hya⟩ := hdense y hy
    have hau := dist_triangle a y u
    rw [dist_comm a y, hyu] at hau
    linarith [hall a ha]
  obtain ⟨a, ha, hua⟩ := hdense u hcu
  rw [dist_comm u a] at hua
  exact ⟨ρ, (hall a ha).trans_lt hua, hxu, hsphere⟩

private theorem mem_interior_convexHull_of_dense
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Finset E) {x : E} {ε : ℝ} (hε : 0 < ε)
    (hdense : ∀ y ∈ Metric.closedBall x (2 * ε), ∃ a ∈ S, dist y a < ε) :
    x ∈ interior (convexHull ℝ (S : Set E)) := by
  apply interior_maximal (t := Metric.ball x ε) _ Metric.isOpen_ball (Metric.mem_ball_self hε)
  intro y hy
  by_contra hnot
  obtain ⟨f, b, hyf, hf⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (S : Set E)) (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed hnot
  have ha (a : E) (ha : a ∈ S) : f y < f a :=
    hyf.trans (hf a (subset_convexHull ℝ (S : Set E) ha))
  obtain ⟨a₀, ha₀, -⟩ := hdense x (Metric.mem_closedBall_self (by linarith))
  let u := (InnerProductSpace.toDual ℝ E).symm f
  have huf (v : E) : ⟪u, v⟫_ℝ = f v := InnerProductSpace.toDual_symm_apply
  have hu : ‖u‖ ≠ 0 := by
    intro h
    have hu0 := norm_eq_zero.mp h
    have hh := ha a₀ ha₀
    rw [← huf, ← huf, hu0, inner_zero_left, inner_zero_left] at hh
    exact (lt_irrefl _) hh
  let z := y - (ε / ‖u‖) • u
  have hz : dist z y = ε := by
    rw [dist_eq_norm, show z - y = -((ε / ‖u‖) • u) by dsimp [z]; abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu))),
      div_mul_cancel₀ _ hu]
  have hzx : z ∈ Metric.closedBall x (2 * ε) := by
    rw [Metric.mem_closedBall]
    exact (dist_triangle z y x).trans (by rw [hz]; linarith [Metric.mem_ball.mp hy])
  obtain ⟨a, haS, hza⟩ := hdense z hzx
  have hnorm : ‖a - z‖ < ε := by simpa [dist_comm z a, dist_eq_norm] using hza
  have hcomp : f a - f z ≤ ‖u‖ * ‖a - z‖ := by
    rw [← map_sub, ← huf]
    exact real_inner_le_norm _ _
  have hdrop : f y - f z = ε * ‖u‖ := by
    rw [← map_sub, show y - z = (ε / ‖u‖) • u by dsimp [z]; abel,
      map_smul, smul_eq_mul, ← huf, real_inner_self_eq_norm_sq]
    field_simp
  have hh := mul_lt_mul_of_pos_left hnorm (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu))
  linarith [ha a haS]

private theorem exists_local_delaunay_complex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Finset E) {x : E} {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (hdense : ∀ y ∈ Metric.closedBall x (R + 2 * ε), ∃ a ∈ S, dist y a < ε)
    (hgen : ∀ s : Finset E, IsEmptySphereCell S s → AffineIndependent ℝ ((↑) : s → E)) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ Metric.closedBall x R ⊆ K.space ∧
      ∀ s ∈ K.faces, ∃ u : E, ∃ ρ < ε, ∃ t : Finset E,
        s ⊆ t ∧ t ⊆ S ∧
        ∀ a ∈ S, ρ ≤ dist a u ∧ (dist a u = ρ ↔ a ∈ t) := by
  classical
  have hdense' (z : E) (hz : z ∈ Metric.closedBall x R) :
      ∀ y ∈ Metric.closedBall z (2 * ε), ∃ a ∈ S, dist y a < ε := by
    intro y hy
    apply hdense
    exact (dist_triangle y z x).trans (by
      linarith [Metric.mem_closedBall.mp hy, Metric.mem_closedBall.mp hz])
  let cells := {s : Finset E | IsEmptySphereCell S s ∧
    (convexHull ℝ (s : Set E) ∩ Metric.closedBall x R).Nonempty}
  let K := simplicialComplexOfCells cells
    (fun s hs => hgen s hs.1) (by
      intro s hs t ht
      obtain ⟨-, hsS, u, r, hu⟩ := hs.1
      obtain ⟨-, htS, v, q, hv⟩ := ht.1
      rw [← Finset.coe_inter, convexHull_inter_of_empty_spheres
        (show (s : Set E) ⊆ (S : Set E) from hsS)
        (show (t : Set E) ⊆ (S : Set E) from htS) hu hv])
  have hface (s : Finset E) : s ∈ K.faces ↔ s.Nonempty ∧ ∃ t ∈ cells, s ⊆ t := by
    change (∃ t ∈ cells, s ⊆ t) ∧ s ≠ ∅ ↔ _
    rw [Finset.nonempty_iff_ne_empty, and_comm]
  have hfin : K.faces.Finite := by
    apply (S.powerset.finite_toSet).subset
    intro s hs
    obtain ⟨-, t, ht, hst⟩ := (hface s).mp hs
    exact Finset.mem_powerset.mpr (hst.trans ht.1.2.1)
  refine ⟨K, hfin, ?_, ?_⟩
  · intro z hz
    obtain ⟨s, hs, hzs⟩ := mem_emptySphereCell_of_mem_interior S
      (mem_interior_convexHull_of_dense S hε (hdense' z hz))
    refine SimplicialComplex.mem_space_iff.mpr ⟨s, (hface s).mpr ?_, hzs⟩
    exact ⟨hs.1, s, ⟨hs, z, hzs, hz⟩, Subset.rfl⟩
  · intro s hs
    obtain ⟨-, t, ht, hst⟩ := (hface s).mp hs
    obtain ⟨⟨htne, htS, u, r, hu⟩, z, hzt, hzx⟩ := ht
    obtain ⟨ρ, hρ, -, htρ⟩ := emptySphereCell_radius_lt_of_dense hε
      (hdense' z hzx) htne htS hu hzt
    obtain ⟨b, hb⟩ := htne
    have hρ0 : 0 ≤ ρ := htρ b hb ▸ dist_nonneg
    have hρr : ρ ^ 2 = r := by
      rw [← htρ b hb, dist_eq_norm]
      exact (hu b (htS hb)).2.mpr hb
    refine ⟨u, ρ, hρ, t, hst, htS, fun a ha => ⟨?_, ⟨?_, htρ a⟩⟩⟩
    · have h := (hu a ha).1
      rw [← dist_eq_norm, ← hρr] at h
      nlinarith [dist_nonneg (x := a) (y := u)]
    · intro h
      exact (hu a ha).2.mp (by rw [← dist_eq_norm, h, hρr])

private theorem affineIndependent_of_lifts_on_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Finset E} {u : E} {r : ℝ} (hs : ∀ a ∈ s, ‖a - u‖ ^ 2 = r)
    (h : AffineIndependent ℝ (fun a : s => (a.val, ‖a.val‖ ^ 2))) :
    AffineIndependent ℝ ((↑) : s → E) := by
  let L := (AffineMap.id ℝ E).prod (sphereSupport u r)
  apply AffineIndependent.of_comp L
  convert h using 1
  funext a
  have he : sphereSupport u r a.val = ‖a.val‖ ^ 2 := by
    have ht := sphereSupport_sub_norm_sq u a.val r
    rw [hs a.val a.property] at ht
    linarith
  exact Prod.ext rfl he

private theorem emptySphereCell_affineIndependent_of_lifts_generic
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Finset E}
    (hgen : ∀ t : Finset E, t ⊆ S → t.card ≤ Module.finrank ℝ E + 2 →
      AffineIndependent ℝ (fun a : t => (a.val, ‖a.val‖ ^ 2)))
    {s : Finset E} (hs : IsEmptySphereCell S s) :
    AffineIndependent ℝ ((↑) : s → E) := by
  obtain ⟨-, hsS, u, r, hu⟩ := hs
  have hsub (t : Finset E) (ht : t ⊆ s) (hc : t.card ≤ Module.finrank ℝ E + 2) :
      AffineIndependent ℝ ((↑) : t → E) :=
    affineIndependent_of_lifts_on_sphere
      (fun a ha => (hu a (hsS (ht ha))).2.mpr (ht ha)) (hgen t (ht.trans hsS) hc)
  apply hsub s Subset.rfl
  by_contra! hn
  obtain ⟨t, ht, hc⟩ := Finset.exists_subset_card_eq (s := s) hn.le
  have hbound := (hsub t ht hc.le).card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  simp only [Fintype.card_coe, hc] at hbound
  omega

private theorem empty_interior_convexHull_of_card_lt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Finset E} (ha : AffineIndependent ℝ ((↑) : s → E))
    (hc : s.card < Module.finrank ℝ E + 1) :
    interior (convexHull ℝ (s : Set E)) = ∅ := by
  by_contra! hn
  have hspan := affineSpan_eq_top_of_nonempty_interior hn
  have heq : Set.range ((↑) : s → E) = (s : Set E) := Subtype.range_coe_subtype
  rw [← heq] at hspan
  have hc' := ha.affineSpan_eq_top_iff_card_eq_finrank_add_one.mp hspan
  simp only [Fintype.card_coe] at hc'
  omega

set_option maxHeartbeats 900000 in
private theorem local_full_delaunay_cover
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Finset E) {x : E} {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (hdense : ∀ y ∈ Metric.closedBall x (R + 2 * ε), ∃ a ∈ S, dist y a < ε)
    (hgen : ∀ s : Finset E, IsEmptySphereCell S s → AffineIndependent ℝ ((↑) : s → E)) :
    ∀ z ∈ Metric.closedBall x R, ∃ s, IsEmptySphereCell S s ∧
      s.card = Module.finrank ℝ E + 1 ∧ z ∈ convexHull ℝ (s : Set E) := by
  classical
  let small := {s : Finset E | IsEmptySphereCell S s ∧ s.card < Module.finrank ℝ E + 1}
  let full := {s : Finset E | IsEmptySphereCell S s ∧ s.card = Module.finrank ℝ E + 1}
  let good := ⋃ s ∈ full, convexHull ℝ (s : Set E)
  have hFinSmall : small.Finite := S.powerset.finite_toSet.subset fun s hs => Finset.mem_powerset.mpr hs.1.2.1
  have hFinFull : full.Finite := S.powerset.finite_toSet.subset fun s hs => Finset.mem_powerset.mpr hs.1.2.1
  have hclosed (s : Finset E) : IsClosed (convexHull ℝ (s : Set E)) :=
    (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  let bad (s : Finset E) : Set E := (convexHull ℝ (s : Set E))ᶜ
  have hdenseSmall : Dense (⋂ s ∈ small, bad s) := by
    refine dense_biInter_of_isOpen (S := small) (f := bad) (fun s _ => (hclosed s).isOpen_compl) hFinSmall.countable ?_
    intro s (hs : IsEmptySphereCell S s ∧ s.card < Module.finrank ℝ E + 1)
    exact interior_eq_empty_iff_dense_compl.mp
      (empty_interior_convexHull_of_card_lt (hgen s hs.1) hs.2)
  have hgood : IsClosed good := hFinFull.isClosed_biUnion fun s _ => hclosed s
  have hball : Metric.ball x R ⊆ closure good := by
    intro y hy
    apply Metric.mem_closure_iff.mpr
    intro δ hδ
    let U := Metric.ball x R ∩ Metric.ball y δ
    have hyU : y ∈ U := ⟨hy, Metric.mem_ball_self hδ⟩
    obtain ⟨w, hw, hws⟩ := hdenseSmall.inter_open_nonempty U
      (Metric.isOpen_ball.inter Metric.isOpen_ball) ⟨y, hyU⟩
    have hwR := Metric.ball_subset_closedBall hw.1
    have hd (q : E) (hq : q ∈ Metric.closedBall w (2 * ε)) :
        ∃ a ∈ S, dist q a < ε := by
      apply hdense
      exact (dist_triangle q w x).trans (by
        linarith [Metric.mem_closedBall.mp hq, Metric.mem_closedBall.mp hwR])
    obtain ⟨s, hs, hws'⟩ := mem_emptySphereCell_of_mem_interior S
      (mem_interior_convexHull_of_dense S hε hd)
    have hcard : s.card = Module.finrank ℝ E + 1 := by
      have hc := (hgen s hs).card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      simp only [Fintype.card_coe] at hc
      by_contra hne
      have hsmall : s ∈ small := ⟨hs, lt_of_le_of_ne hc hne⟩
      exact (mem_iInter₂.mp hws s hsmall) hws'
    exact ⟨w, mem_iUnion₂.mpr ⟨s, ⟨hs, hcard⟩, hws'⟩, by simpa [dist_comm] using hw.2⟩
  rw [hgood.closure_eq] at hball
  have hcover := closure_mono hball
  rw [closure_ball x hR.ne', hgood.closure_eq] at hcover
  intro z hz
  obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.mp (hcover hz)
  exact ⟨s, hs.1, hs.2, hzs⟩

private theorem emptySphereCell_iff_of_agree_near
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S T s : Finset E} {x : E} {ε : ℝ} (hε : 0 < ε)
    (hdS : ∀ y ∈ Metric.closedBall x (2 * ε), ∃ a ∈ S, dist y a < ε)
    (hdT : ∀ y ∈ Metric.closedBall x (2 * ε), ∃ a ∈ T, dist y a < ε)
    (hST : ∀ y ∈ Metric.ball x (2 * ε), y ∈ S ↔ y ∈ T)
    (hx : x ∈ convexHull ℝ (s : Set E)) :
    IsEmptySphereCell S s ↔ IsEmptySphereCell T s := by
  have transfer (A B : Finset E)
      (hA : ∀ y ∈ Metric.closedBall x (2 * ε), ∃ a ∈ A, dist y a < ε)
      (hAB : ∀ y ∈ Metric.ball x (2 * ε), y ∈ A ↔ y ∈ B)
      (hs : IsEmptySphereCell A s) : IsEmptySphereCell B s := by
    obtain ⟨hsne, hsA, u, r, hu⟩ := hs
    obtain ⟨ρ, hρ, hxρ, hEq⟩ := emptySphereCell_radius_lt_of_dense hε hA hsne hsA hu hx
    obtain ⟨b, hb⟩ := hsne
    have hρ0 : 0 ≤ ρ := hEq b hb ▸ dist_nonneg
    have hρr : ρ ^ 2 = r := by
      rw [← hEq b hb, dist_eq_norm]
      exact (hu b (hsA hb)).2.mpr hb
    have hnear (a : E) (ha : dist a u ≤ ρ) : a ∈ Metric.ball x (2 * ε) := by
      rw [Metric.mem_ball]
      have htri := dist_triangle a u x
      rw [dist_comm u x] at htri
      linarith
    refine ⟨⟨b, hb⟩, fun a ha => (hAB a (hnear a (hEq a ha).le)).mp (hsA ha), u, r, ?_⟩
    intro a ha
    by_cases h : a ∈ Metric.ball x (2 * ε)
    · exact hu a ((hAB a h).mpr ha)
    · have hd : ρ < dist a u := lt_of_not_ge (fun h' => h (hnear a h'))
      have hlt : r < ‖a - u‖ ^ 2 := by
        rw [← dist_eq_norm, ← hρr]
        nlinarith [sq_nonneg (dist a u - ρ)]
      exact ⟨hlt.le, iff_of_false hlt.ne' (fun hs' => h (hnear a (hEq a hs').le))⟩
  exact ⟨transfer S T hdS hST, transfer T S hdT (fun y hy => (hST y hy).symm)⟩

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {I ι : Type*} [DecidableEq I] [DecidableEq E] [Fintype ι] [DecidableEq ι]

private theorem emptySphereCell_image_tuple
    (A : Finset I) (P : I → E) (s : Option ι → I) (hs : ∀ i, s i ∈ A)
    (hP : Set.InjOn P (A : Set I)) :
    IsEmptySphereCell (A.image P) (Finset.univ.image (P ∘ s)) ↔
      ∃ u : E, (∀ i, dist (P (s i)) u ^ 2 = dist (P (s none)) u ^ 2) ∧
        ∀ j ∈ A, j ∉ range s → dist (P (s none)) u ^ 2 < dist (P j) u ^ 2 := by
  classical
  have hmem (j : I) (hj : j ∈ A) :
      P j ∈ Finset.univ.image (P ∘ s) ↔ j ∈ range s := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_range, Function.comp_apply]
    exact ⟨fun ⟨i, he⟩ => ⟨i, hP (hs i) hj he⟩, fun ⟨i, he⟩ => ⟨i, congrArg P he⟩⟩
  constructor
  · rintro ⟨_, _, u, r, hp⟩
    have hr (i : Option ι) : dist (P (s i)) u ^ 2 = r := by
      rw [dist_eq_norm]
      exact (hp _ (Finset.mem_image_of_mem _ (hs i))).2.mpr
        ((hmem _ (hs i)).mpr (mem_range_self i))
    refine ⟨u, fun i => (hr i).trans (hr none).symm, fun j hj hjs => ?_⟩
    obtain ⟨h₁, h₂⟩ := hp _ (Finset.mem_image_of_mem P hj)
    rw [hr none, dist_eq_norm]
    exact lt_of_le_of_ne h₁ (fun he => hjs ((hmem j hj).mp (h₂.mp he.symm)))
  · rintro ⟨u, hu, he⟩
    refine ⟨⟨P (s none), Finset.mem_image_of_mem _ (Finset.mem_univ none)⟩, ?_,
      u, dist (P (s none)) u ^ 2, ?_⟩
    · intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image_of_mem P (hs i)
    · intro a ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
      rw [← dist_eq_norm, hmem j hj]
      by_cases hjs : j ∈ range s
      · obtain ⟨i, rfl⟩ := hjs
        rw [hu i]
        exact ⟨le_rfl, iff_of_true rfl (mem_range_self i)⟩
      · have hh := he j hj hjs
        exact ⟨hh.le, iff_of_false hh.ne' hjs⟩

private theorem local_emptySphereCell_extend
    (A B : Finset I) (Q : I → E) (s : Option ι → I) (hs : ∀ i, s i ∈ A ∩ B)
    (hQ : Set.InjOn Q (B : Set I))
    {ε : ℝ} (hε : 0 < ε)
    (hnear : ∀ j ∈ B, dist (Q j) (Q (s none)) < 3 * ε → j ∈ A)
    (hdense : ∀ y ∈ Metric.closedBall (Q (s none)) (2 * ε),
      ∃ j ∈ B, dist y (Q j) < ε)
    (h : IsEmptySphereCell ((A ∩ B).image Q) (Finset.univ.image (Q ∘ s))) :
    IsEmptySphereCell (B.image Q) (Finset.univ.image (Q ∘ s)) := by
  classical
  let t := Finset.univ.image (Q ∘ s)
  have hsn : Q (s none) ∈ t := Finset.mem_image_of_mem _ (Finset.mem_univ none)
  have hden : ∀ y ∈ Metric.closedBall (Q (s none)) (2 * ε),
      ∃ z ∈ (A ∩ B).image Q, dist y z < ε := by
    intro y hy
    obtain ⟨j, hj, hjclose⟩ := hdense y hy
    have hq : dist (Q j) (Q (s none)) < 3 * ε := by
      have hh := dist_triangle (Q j) y (Q (s none))
      rw [dist_comm (Q j) y] at hh
      linarith [Metric.mem_closedBall.mp hy]
    exact ⟨Q j, Finset.mem_image_of_mem Q (Finset.mem_inter.mpr ⟨hnear j hj hq, hj⟩), hjclose⟩
  obtain ⟨hne, hsub, u, r, hu⟩ := h
  obtain ⟨ρ, hρ, huρ, hbρ⟩ := emptySphereCell_radius_lt_of_dense hε hden hne hsub hu
    (subset_convexHull ℝ _ hsn)
  have hsq : dist (Q (s none)) u ^ 2 = r := by
    rw [dist_eq_norm]
    exact (hu _ (hsub hsn)).2.mpr hsn
  apply (emptySphereCell_image_tuple B Q s (fun i => (Finset.mem_inter.mp (hs i)).2) hQ).mpr
  refine ⟨u, ?_, fun j hj hjs => ?_⟩
  · intro i
    rw [hsq, dist_eq_norm]
    have hi : Q (s i) ∈ t := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact (hu _ (hsub hi)).2.mpr hi
  · by_cases hja : j ∈ A
    · have hi := hu (Q j) (Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hja, hj⟩))
      rw [← dist_eq_norm] at hi
      rw [hsq]
      exact lt_of_le_of_ne hi.1 (fun he => by
        obtain ⟨i, _, hPi⟩ := Finset.mem_image.mp (hi.2.mp he.symm)
        exact hjs ⟨i, hQ (Finset.mem_inter.mp (hs i)).2 hj hPi⟩)
    · have hd : 3 * ε ≤ dist (Q j) (Q (s none)) := le_of_not_gt (fun hh => hja (hnear j hj hh))
      have htr := dist_triangle (Q j) u (Q (s none))
      rw [dist_comm u (Q (s none)), hbρ _ hsn] at htr
      have hlt : ρ < dist (Q j) u := by linarith
      rw [hbρ _ hsn]
      exact pow_lt_pow_left₀ hlt ((hbρ _ hsn) ▸ dist_nonneg) (by decide)

private theorem local_emptySphereCell_transfer
    (hc : Fintype.card ι = Module.finrank ℝ E) (R margin : ℝ) (hmargin : 0 < margin) :
    ∃ η > 0, ∀ {J : Type} [DecidableEq J] (A B : Finset J) (P Q : J → E) (s : Option ι → J)
      (hs : ∀ i, s i ∈ A ∩ B)
      (hP : Set.InjOn P (A : Set J)) (hQ : Set.InjOn Q (B : Set J))
      {ε : ℝ}, 0 < ε →
      (∀ j ∈ B, dist (Q j) (Q (s none)) < 3 * ε → j ∈ A) →
      (∀ y ∈ Metric.closedBall (Q (s none)) (2 * ε), ∃ j ∈ B, dist y (Q j) < ε) →
      (∀ i, ‖P (s i)‖ ≤ R) →
      margin ≤ |(distanceGram (fun i j => dist (P (s i)) (P (s j)) ^ 2)).det| →
      (distanceGram (fun i j => dist (Q (s i)) (Q (s j)) ^ 2)).det ≠ 0 →
      (∀ k ∈ A ∩ B, k ∉ range s → ‖P k‖ ≤ R ∧
        margin ≤ |(liftedDistanceGram (fun i j =>
          dist (withProbe (P ∘ s) (P k) i) (withProbe (P ∘ s) (P k) j) ^ 2)).det| ∧
        ∀ i j, |dist (withProbe (P ∘ s) (P k) i) (withProbe (P ∘ s) (P k) j) ^ 2 -
          dist (withProbe (Q ∘ s) (Q k) i) (withProbe (Q ∘ s) (Q k) j) ^ 2| < η) →
      IsEmptySphereCell (A.image P) (Finset.univ.image (P ∘ s)) →
      IsEmptySphereCell (B.image Q) (Finset.univ.image (Q ∘ s)) := by
  obtain ⟨η, hη, htrans⟩ := uniform_empty_sphere_transfer (E := E) (ι := ι)
    hc R margin hmargin
  refine ⟨η, hη, fun {J} _ A B P Q s hs hP hQ ε hε hnear hdense hR hm hdet hclose hcell => ?_⟩
  obtain ⟨u, hu, hu'⟩ := (emptySphereCell_image_tuple A P s
    (fun i => (Finset.mem_inter.mp (hs i)).1) hP).mp hcell
  obtain ⟨v, hv, hv'⟩ := (htrans (P ∘ s) (Q ∘ s) P Q ({k | k ∈ A ∩ B ∧ k ∉ range s})
    hR hm hdet (fun k hk => hclose k hk.1 hk.2)).mp
    ⟨u, hu, fun k hk => hu' k (Finset.mem_inter.mp hk.1).1 hk.2⟩
  apply local_emptySphereCell_extend A B Q s hs hQ hε hnear hdense
  exact (emptySphereCell_image_tuple (A ∩ B) Q s hs (hQ.mono
    (by intro j hj; exact (Finset.mem_inter.mp hj).2))).mpr
      ⟨v, hv, fun j hj hjs => hv' j ⟨hj, hjs⟩⟩

end

section

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [DecidableEq I] [DecidableEq E]

private theorem sample_lift_affineIndependent {n : ℕ} (A : Finset I) (P : I → E)
    (h : ∀ k : Fin (n + 1), ∀ q : Option (Option (Fin k.val)) ↪ I,
      (∀ i, q i ∈ A) → extendMargin (n := n) (P ∘ q) ≠ 0)
    (s : Finset E) (hs : s ⊆ A.image P) (hn : s.card ≤ n + 2) :
    AffineIndependent ℝ (fun x : s => (x.val, ‖x.val‖ ^ 2)) := by
  classical
  by_cases hc : s.card ≤ 1
  · haveI : Subsingleton s := Fintype.card_le_one_iff_subsingleton.mp (by simpa using hc)
    exact affineIndependent_of_subsingleton ℝ _
  let k : Fin (n + 1) := ⟨s.card - 2, by omega⟩
  let e : Option (Option (Fin k.val)) ≃ s := Fintype.equivOfCardEq (by
    simp only [Fintype.card_option, Fintype.card_fin, Fintype.card_coe]
    change s.card - 2 + 1 + 1 = s.card
    omega)
  have hex (x : s) : ∃ i ∈ A, P i = x.val := Finset.mem_image.mp (hs x.property)
  choose l hl hPL using hex
  have hinj : Injective l := by
    intro x y he
    exact Subtype.ext ((hPL x).symm.trans ((congrArg P he).trans (hPL y)))
  let q : Option (Option (Fin k.val)) ↪ I := e.toEmbedding.trans ⟨l, hinj⟩
  have hq (i) : P (q i) = (e i).val := hPL _
  have hh := h k q (fun i => hl (e i))
  have hAI : AffineIndependent ℝ (paraboloidLift ∘ P ∘ q) := by
    by_cases hk : k.val < n
    · have hnz : plainMargin (P ∘ q) ≠ 0 := by
        simpa only [extendMargin, if_pos hk] using hh
      exact affineIndependent_paraboloid_of_affineIndependent ((distanceGram_ne_zero_iff _).mp hnz)
    · have hnz : liftMargin (P ∘ q) ≠ 0 := by
        simpa only [extendMargin, if_neg hk] using hh
      exact (liftedDistanceGram_ne_zero_iff _).mp hnz
  let U : WithLp 2 (E × ℝ) →ᵃ[ℝ] E × ℝ := (WithLp.linearEquiv 2 ℝ (E × ℝ)).toLinearMap.toAffineMap
  have hAI' := (AffineIndependent.comp_embedding e.symm.toEmbedding hAI).map' U
    (WithLp.linearEquiv 2 ℝ (E × ℝ)).injective
  convert hAI' using 1
  funext x
  change (x.val, ‖x.val‖ ^ 2) = U (paraboloidLift (P (q (e.symm x))))
  rw [hq, e.apply_symm_apply]
  rfl

end

end

section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private theorem graphChart_scaled_projection_dist_upper
    {S : Set F} {r : F → F} {a x y : F} {ρ δ : ℝ} {ε : ℝ≥0}
    (G : GraphChart E S r a ρ ε) (hδ : 0 < δ)
    (hx : x ∈ Metric.closedBall a ρ) (hy : y ∈ Metric.closedBall a ρ)
    (hxS : x ∈ S) (hyS : y ∈ S) :
    dist x y ≤ (1 + (ε : ℝ)) * δ *
      dist (δ⁻¹ • G.proj (x - a)) (δ⁻¹ • G.proj (y - a)) := by
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ),
    ← mul_assoc, mul_assoc (1 + (ε : ℝ)), mul_inv_cancel₀ hδ.ne', mul_one]
  exact (graphChart_dist_bounds G hx hy hxS hyS).2

private theorem emptySphereCell_dist_lt_of_mem_convexHull
    {S s : Finset E} {x : E} {ε : ℝ} (hε : 0 < ε)
    (hdense : ∀ y ∈ Metric.closedBall x (2 * ε), ∃ a ∈ S, dist y a < ε)
    (hs : IsEmptySphereCell S s) (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∀ a ∈ s, dist a x < 2 * ε := by
  obtain ⟨hne, hsub, u, r, hu⟩ := hs
  obtain ⟨ρ, hρ, _, haρ⟩ := emptySphereCell_radius_lt_of_dense hε hdense hne hsub hu hx
  have hxball : x ∈ Metric.closedBall u ρ :=
    convexHull_min (fun a ha => Metric.mem_closedBall.mpr (haρ a ha).le)
      (convex_closedBall _ _) hx
  intro a ha
  have htr := dist_triangle a u x
  rw [haρ a ha, dist_comm u x] at htr
  linarith only [hρ, htr, Metric.mem_closedBall.mp hxball]

end
open scoped RealInnerProductSpace Matrix

section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [Fintype ι]

private noncomputable def coordCLM (b : AffineBasis ι ℝ E) (i : ι) : E →L[ℝ] ℝ :=
  (⟨b.coord i, (b.coord i).continuous_of_finiteDimensional⟩ : E →ᴬ[ℝ] ℝ).contLinear

private noncomputable def interpolation (b : AffineBasis ι ℝ E) (v : ι → F) (x : E) : F :=
  ∑ i, b.coord i x • v i

private theorem hasFDerivAt_interpolation (b : AffineBasis ι ℝ E) (v : ι → F) (x : E) :
    HasFDerivAt (interpolation b v) (∑ i, (coordCLM b i).smulRight (v i)) x := by
  apply HasFDerivAt.fun_sum
  intro i _
  let C : E →ᴬ[ℝ] ℝ := ⟨b.coord i, (b.coord i).continuous_of_finiteDimensional⟩
  exact C.hasFDerivAt.smul_const (v i)

private theorem coord_nonneg_on_convexHull (b : AffineBasis ι ℝ E) (i : ι)
    {x : E} (hx : x ∈ convexHull ℝ (range b)) : 0 ≤ b.coord i x := by
  classical
  have hsub : range b ⊆ b.coord i ⁻¹' Ici 0 := by
    rintro _ ⟨j, rfl⟩
    change 0 ≤ b.coord i (b j)
    rw [AffineBasis.coord_apply]
    split <;> norm_num
  exact convexHull_min hsub ((convex_Ici (0 : ℝ)).affine_preimage (b.coord i)) hx

private theorem interpolation_eq_affine (b : AffineBasis ι ℝ E) (A : E →ᴬ[ℝ] F) :
    interpolation b (A ∘ b) = A := by
  funext x
  have hw := b.sum_coord_apply_eq_one x
  have hmap := Finset.univ.map_affineCombination b (fun i => b.coord i x) hw A.toAffineMap
  rw [b.affineCombination_coord_eq_self] at hmap
  rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw] at hmap
  exact hmap.symm

private theorem interpolation_compare_affine (b : AffineBasis ι ℝ E) (v : ι → F)
    (A : E →ᴬ[ℝ] F) {ε : ℝ} (hε : ∀ i, ‖v i - A (b i)‖ ≤ ε) (x : E) :
    ‖fderiv ℝ (interpolation b v) x - A.contLinear‖ ≤
      ε * ∑ i, ‖coordCLM b i‖ := by
  have heq : (interpolation b v - (A : E → F)) =
      interpolation b (fun i => v i - A (b i)) := by
    funext y
    change interpolation b v y - A y = _
    rw [← congrFun (interpolation_eq_affine b A) y]
    simp only [interpolation, Function.comp_apply, smul_sub, Finset.sum_sub_distrib]
  have hv := hasFDerivAt_interpolation b v x
  rw [hv.fderiv, ← (hv.sub A.hasFDerivAt).fderiv, heq,
    (hasFDerivAt_interpolation b _ x).fderiv]
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [ContinuousLinearMap.norm_smulRight_apply, mul_comm ‖coordCLM b i‖]
    exact mul_le_mul_of_nonneg_right (hε i) (norm_nonneg _)

private theorem interpolation_compare_affine_on_convexHull (b : AffineBasis ι ℝ E) (v : ι → F)
    (A : E →ᴬ[ℝ] F) {ε : ℝ} (hε : ∀ i, ‖v i - A (b i)‖ ≤ ε)
    {x : E} (hx : x ∈ convexHull ℝ (range b)) : ‖interpolation b v x - A x‖ ≤ ε := by
  rw [← congrFun (interpolation_eq_affine b A) x]
  simp only [interpolation, Function.comp_apply, ← Finset.sum_sub_distrib, ← smul_sub]
  apply (norm_sum_le _ _).trans
  have heq : (∑ i, b.coord i x * ε) = ε := by
    rw [← Finset.sum_mul, b.sum_coord_apply_eq_one x, one_mul]
  rw [← heq]
  apply Finset.sum_le_sum
  intro i _
  have hi := coord_nonneg_on_convexHull b i hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hi]
  exact mul_le_mul_of_nonneg_left (hε i) hi

end

section

section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

private theorem coordCLM_from_gram (b : AffineBasis (Option ι) ℝ E) (w : E) :
    let G := Matrix.gram ℝ (fun i => b (some i) - b none)
    let c := G⁻¹ *ᵥ (fun i => ⟪b (some i) - b none, w⟫)
    (∀ i : ι, coordCLM b (some i) w = c i) ∧
      coordCLM b none w = -∑ i : ι, c i := by
  classical
  dsimp only
  let v (i : ι) := b (some i) - b none
  let G := Matrix.gram ℝ v
  have hv : LinearIndependent ℝ v :=
    (affineIndependent_iff_linearIndependent_vsub ℝ (fun i => b i) none).mp b.ind |>.comp
      (fun i => ⟨some i, Option.some_ne_none i⟩) (fun _ _ h => Option.some.inj (congrArg Subtype.val h))
  have hG : G.det ≠ 0 := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hv
  have hsum : w = ∑ i : ι, coordCLM b (some i) w • v i := by
    have hb := b.affineCombination_coord_eq_self (w + b none)
    rw [Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _
      (b.sum_coord_apply_eq_one _) (b none)] at hb
    rw [Finset.weightedVSubOfPoint_apply] at hb
    apply add_right_cancel (b := b none)
    rw [← hb, Fintype.sum_option]
    simp only [vsub_self, smul_zero, zero_add, vadd_eq_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← vadd_eq_add, AffineMap.map_vadd, b.coord_apply_ne (Option.some_ne_none i)]
    simp [coordCLM, vsub_eq_sub, v]
  have hm : G *ᵥ (fun i => coordCLM b (some i) w) = fun i => ⟪v i, w⟫ := by
    funext i
    rw [Matrix.mulVec, dotProduct]
    conv_rhs => rw [hsum]
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ => by
      change (Matrix.gram ℝ v) i j * _ = _
      rw [Matrix.gram_apply, real_inner_smul_right, mul_comm]
  have hc :
      (fun i => coordCLM b (some i) w) = G⁻¹ *ᵥ (fun i => ⟪v i, w⟫) := by
    rw [← hm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG),
      Matrix.one_mulVec]
  refine ⟨fun i => congrFun hc i, ?_⟩
  change coordCLM b none w = -∑ i : ι, (G⁻¹ *ᵥ fun j => ⟪v j, w⟫) i
  rw [← hc]
  have heq (i : Option ι) : coordCLM b i w = b.coord i (w + b none) - b.coord i (b none) := by
    rw [← vadd_eq_add, AffineMap.map_vadd]
    simp [coordCLM]
  have hzero : (∑ i : Option ι, coordCLM b i w) = 0 := by
    simp_rw [heq]
    rw [Finset.sum_sub_distrib, b.sum_coord_apply_eq_one, b.sum_coord_apply_eq_one, sub_self]
  rw [Fintype.sum_option] at hzero
  linarith

end

section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

private theorem uniform_coordCLM_bound (R η : ℝ) (hη : 0 < η) :
    ∃ C > 0, ∀ b : AffineBasis (Option ι) ℝ E, (∀ i, ‖b i‖ ≤ R) →
      η ≤ |(distanceGram (fun i j => dist (b i) (b j) ^ 2)).det| →
      ∑ i, ‖coordCLM b i‖ ≤ C := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let d (p : Option ι → E) (i j : Option ι) : ℝ := dist (p i) (p j) ^ 2
  let G (p : Option ι → E) := distanceGram (d p)
  let Q := {p : Option ι → E | ∀ i, ‖p i‖ ≤ R} ∩ {p | η ≤ |(G p).det|}
  have hcG : Continuous G :=
    continuous_distanceGram.comp
      (continuous_pi fun i => continuous_pi fun j => ((continuous_apply i).dist (continuous_apply j)).pow 2)
  have hQ : IsCompact Q := by
    apply IsCompact.inter_right _ (isClosed_le continuous_const hcG.matrix_det.abs)
    convert (isCompact_univ_pi fun _ : Option ι => isCompact_closedBall (0 : E) R) using 1
    ext p
    simp [Set.mem_pi, Metric.mem_closedBall, dist_zero_right]
  let T := Q ×ˢ Metric.closedBall (0 : E) 1
  let c (z : (Option ι → E) × E) :=
    (G z.1)⁻¹ *ᵥ fun i => ⟪z.1 (some i) - z.1 none, z.2⟫
  let f (z : (Option ι → E) × E) := (∑ i, |c z i|) + |∑ i, c z i|
  have hcont : ContinuousOn f T := by
    intro z hz
    have hd : (G z.1).det ≠ 0 := abs_pos.mp (hη.trans_le hz.1.2)
    have hInv : ContinuousAt (fun z : (Option ι → E) × E => (G z.1)⁻¹) z := by
      refine (continuousAt_matrix_inv (G z.1) ?_).comp_of_eq
        (hcG.comp continuous_fst).continuousAt rfl
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hd
    have hci (i : ι) : ContinuousAt (fun z => c z i) z := by
      apply tendsto_finsetSum Finset.univ
      intro j _
      have hEval : Continuous (fun m : Matrix ι ι ℝ => m i j) :=
        (continuous_apply j).comp (continuous_apply i)
      have hEntry : ContinuousAt (fun z : (Option ι → E) × E => (G z.1)⁻¹ i j) z :=
        hEval.continuousAt.comp_of_eq hInv rfl
      have hInner : Continuous (fun z : (Option ι → E) × E => ⟪z.1 (some j) - z.1 none, z.2⟫) :=
        (((continuous_apply (some j)).comp continuous_fst).sub
          ((continuous_apply none).comp continuous_fst)).inner continuous_snd
      exact hEntry.mul hInner.continuousAt
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.add
    · exact tendsto_finsetSum Finset.univ (fun i _ => (hci i).abs)
    · exact (show ContinuousAt (fun z => ∑ i, c z i) z from
        tendsto_finsetSum Finset.univ (fun i _ => hci i)).abs
  obtain ⟨A, hA⟩ := ((hQ.prod (isCompact_closedBall _ _)).image_of_continuousOn hcont).bddAbove
  let B := max 1 A
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨B * (Fintype.card (Option ι) : ℝ), by positivity, fun b hb hd => ?_⟩
  have hcoord (i : Option ι) : ‖coordCLM b i‖ ≤ B := by
    refine (coordCLM b i).opNorm_le_bound hB.le fun w => ?_
    by_cases hw : w = 0
    · simp [hw]
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let u := ‖w‖⁻¹ • w
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ‖w‖⁻¹)]
      exact inv_mul_cancel₀ hwpos.ne'
    have hz : ((b : Option ι → E), u) ∈ T :=
      ⟨⟨hb, hd⟩, Metric.mem_closedBall.mpr (by simp [dist_zero_right, hu])⟩
    have hfu : f ((b : Option ι → E), u) ≤ B := (hA (mem_image_of_mem f hz)).trans (le_max_right _ _)
    have hsum : ∑ j, |c ((b : Option ι → E), u) j| ≤ B :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans hfu
    have hnorm : ‖coordCLM b i u‖ ≤ B := by
      obtain ⟨hsome, hnone⟩ := coordCLM_from_gram b u
      rw [Real.norm_eq_abs]
      have hgram : G (b : Option ι → E) = Matrix.gram ℝ (fun i => b (some i) - b none) :=
        distanceGram_sqDist (b : Option ι → E)
      cases i with
      | none =>
        rw [hnone, abs_neg, ← hgram]
        change |∑ j, c ((b : Option ι → E), u) j| ≤ B
        exact (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans hfu
      | some i =>
        rw [hsome, ← hgram]
        change |c ((b : Option ι → E), u) i| ≤ B
        exact (Finset.single_le_sum (f := fun j => |c ((b : Option ι → E), u) j|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans hsum
    have hwu : ‖w‖ • u = w := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hwpos.ne', one_smul]
    calc
      ‖coordCLM b i w‖ = ‖w‖ * ‖coordCLM b i u‖ := by
        conv_lhs => rw [← hwu]
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w)]
      _ ≤ B * ‖w‖ := by rw [mul_comm]; gcongr
  calc
    ∑ i, ‖coordCLM b i‖ ≤ ∑ _i : Option ι, B := Finset.sum_le_sum fun i _ => hcoord i
    _ = _ := by simp [mul_comm]

end

section

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

private noncomputable def interpolationAffine (b : AffineBasis ι ℝ E) (v : ι → F) :
    E →ᵃ[ℝ] F :=
  ∑ i, ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (v i)).toAffineMap.comp (b.coord i)

private theorem interpolationAffine_eq (b : AffineBasis ι ℝ E) (v : ι → F) :
    (interpolationAffine b v : E → F) = interpolation b v := by
  funext x
  let ev : (E →ᵃ[ℝ] F) →+ F :=
    { toFun := fun A => A x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (interpolationAffine b v) = interpolation b v x
  rw [interpolationAffine, map_sum]
  rfl

private theorem interpolationAffine_apply_basis (b : AffineBasis ι ℝ E) (v : ι → F) (i : ι) :
    interpolationAffine b v (b i) = v i := by
  classical
  rw [congrFun (interpolationAffine_eq b v)]
  unfold interpolation
  rw [Finset.sum_eq_single i, b.coord_apply_eq, one_smul]
  · intro j _ hji
    rw [b.coord_apply_ne hji, zero_smul]
  · simp

end

section

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [Fintype ι]

end

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def centeredAffine (A : E →L[ℝ] F) (a : E) (b : F) : E →ᴬ[ℝ] F :=
  { toAffineMap :=
      { toFun := fun x => A (x - a) + b
        linear := A.toLinearMap
        map_vadd' := fun p v => by
          change A (v + p - a) + b = A v + (A (p - a) + b)
          rw [add_sub_assoc, map_add, add_assoc] }
    cont := (A.continuous.comp (continuous_id.sub continuous_const)).add continuous_const }

private theorem centeredAffine_apply (A : E →L[ℝ] F) (a : E) (b : F) (x : E) :
    centeredAffine A a b x = A (x - a) + b := rfl

private theorem centeredAffine_contLinear (A : E →L[ℝ] F) (a : E) (b : F) :
    (centeredAffine A a b).contLinear = A := rfl

end

section

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [Fintype ι]

private theorem graphChart_cell_deriv_bound
    {S : Set F} {r : F → F} {a : F} {ρ ε δ D C R : ℝ}
    (G : GraphChart E S r a ρ ε) (hδ : 0 < δ)
    (b : AffineBasis ι ℝ E) (v : ι → F)
    (hC : ∑ i, ‖coordCLM b i‖ ≤ C)
    (hR : ∀ i, ‖v i - (δ • G.inclusion (b i) + a)‖ ≤ ε * δ * R)
    (hεR : 0 ≤ ε * δ * R)
    (x : E) (hx : interpolation b v x ∈ Metric.closedBall a ρ)
    (hD : ‖fderiv ℝ r (interpolation b v x)‖ ≤ D) :
    let g := fun y => δ⁻¹ • G.proj (r (interpolation b v y) - a)
    DifferentiableAt ℝ g x ∧
      ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ E‖ ≤ ε + D * (ε * R * C) := by
  let y := interpolation b v x
  let T := fderiv ℝ r y
  let B := fderiv ℝ (interpolation b v) x
  let A := centeredAffine (δ • G.inclusion) 0 a
  have hv (i : ι) : ‖v i - A (b i)‖ ≤ ε * δ * R := by
    simpa only [A, centeredAffine_apply, sub_zero, ContinuousLinearMap.smul_apply] using hR i
  have hB : ‖B - δ • G.inclusion‖ ≤ (ε * δ * R) * C := by
    refine (interpolation_compare_affine b v A hv x).trans ?_
    exact mul_le_mul_of_nonneg_left hC hεR
  let H := fun z => δ⁻¹ • G.proj (z - a)
  have hH : HasFDerivAt H (δ⁻¹ • G.proj) (r y) := by
    have h := (centeredAffine (δ⁻¹ • G.proj) a (0 : E)).hasFDerivAt (x := r y)
    have hEq : (centeredAffine (δ⁻¹ • G.proj) a (0 : E) : F → E) = H := by
      funext z
      rw [centeredAffine_apply, add_zero, ContinuousLinearMap.smul_apply]
    rwa [hEq, centeredAffine_contLinear] at h
  have hInt : HasFDerivAt (interpolation b v) B x :=
    (hasFDerivAt_interpolation b v x).differentiableAt.hasFDerivAt
  have hF := hH.comp x (((G.retract _ hx).1.differentiableAt (by norm_num)).hasFDerivAt.comp x hInt)
  refine ⟨hF.differentiableAt, ?_⟩
  change ‖fderiv ℝ (H ∘ r ∘ interpolation b v) x - _‖ ≤ _
  rw [show H ∘ r ∘ interpolation b v = H ∘ (r ∘ interpolation b v) from rfl, hF.fderiv]
  let J := (δ⁻¹ • G.proj).comp (T.comp B)
  let J₀ := (G.proj.comp T).comp G.inclusion
  change ‖J - ContinuousLinearMap.id ℝ E‖ ≤ _
  have hdiff : J - J₀ = (δ⁻¹ • G.proj).comp (T.comp (B - δ • G.inclusion)) := by
    apply ContinuousLinearMap.ext
    intro u
    change δ⁻¹ • G.proj (T (B u)) - G.proj (T (G.inclusion u)) =
      δ⁻¹ • G.proj (T (B u - δ • G.inclusion u))
    rw [map_sub, map_smul, map_sub, map_smul, smul_sub, smul_smul,
      inv_mul_cancel₀ hδ.ne', one_smul]
  have hD₀ : 0 ≤ D := (norm_nonneg T).trans hD
  have hbound : ‖J - J₀‖ ≤ D * (ε * R * C) := by
    rw [hdiff]
    calc
      _ ≤ ‖δ⁻¹ • G.proj‖ * ‖T.comp (B - δ • G.inclusion)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (δ⁻¹ * 1) * (D * ((ε * δ * R) * C)) := by
        apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)]
          exact mul_le_mul_of_nonneg_left G.proj_norm (inv_nonneg.mpr hδ.le)
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul hD hB (norm_nonneg _) hD₀)
      _ = D * (ε * R * C) := by field_simp
  have htarget : ‖J₀ - ContinuousLinearMap.id ℝ E‖ ≤ ε := (G.retract _ hx).2
  rw [← sub_add_sub_cancel J J₀ (ContinuousLinearMap.id ℝ E)]
  exact (norm_add_le _ _).trans (by linarith)

end

private theorem graphChart_point_error_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set F} {r : F → F} {a z : F} {ρ : ℝ} {ε : ℝ≥0}
    (G : GraphChart E S r a ρ ε) (hρ : 0 ≤ ρ)
    (hz : z ∈ Metric.closedBall a ρ) (hzS : z ∈ S) :
    ‖z - (G.inclusion (G.proj (z - a)) + a)‖ ≤ (ε : ℝ) * dist z a := by
  let u := G.proj (z - a)
  have hu : ‖u‖ ≤ dist z a := by
    rw [dist_eq_norm]
    exact (G.proj.le_opNorm _).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right G.proj_norm (norm_nonneg (z - a)))
  have huρ : u ∈ Metric.closedBall 0 ρ := by
    rw [mem_closedBall_zero_iff]
    exact hu.trans (Metric.mem_closedBall.mp hz)
  have h := (graphChart_error_lipschitz G).dist_le_mul u huρ 0 (Metric.mem_closedBall_self hρ)
  rw [G.points z hz hzS, G.graph_zero, map_zero, sub_zero, dist_zero_right, dist_eq_norm] at h
  rw [show z - (G.inclusion u + a) = z - G.inclusion u - a by abel]
  exact h.trans (mul_le_mul_of_nonneg_left hu ε.coe_nonneg)

private theorem closedCover_chain {ι : Type*} [Finite ι] (S : ι → Set ℝ)
    (hc : ∀ i, IsClosed (S i ∩ Icc 0 1)) (hcover : Icc 0 1 ⊆ ⋃ i, S i) :
    ∃ (k : ℕ) (p : Fin (k + 1) → ℝ), p 0 = 0 ∧ p (Fin.last k) = 1 ∧
      Monotone p ∧ ∀ i : Fin k, ∃ j, p i.castSucc ∈ S j ∧ p i.succ ∈ S j := by
  classical
  let J := {i : ι // (S i ∩ Icc 0 1).Nonempty}
  have hMax (j : J) : ∃ r, IsGreatest (S j.1 ∩ Icc 0 1) r :=
    (isCompact_Icc.of_isClosed_subset (hc j.1) inter_subset_right).exists_isGreatest j.2
  choose r hr using hMax
  let endpoints := insert (0 : ℝ) (range r)
  have hf : endpoints.Finite := (finite_range r).insert _
  let reachable := {t : ℝ | ∃ (k : ℕ) (p : Fin (k + 1) → ℝ),
    p 0 = 0 ∧ p (Fin.last k) = t ∧ Monotone p ∧
    ∀ i : Fin k, ∃ j, p i.castSucc ∈ S j ∧ p i.succ ∈ S j}
  have hz : 0 ∈ reachable := by
    refine ⟨0, fun _ => 0, rfl, rfl, monotone_const, ?_⟩
    exact Fin.elim0
  obtain ⟨t, ⟨ht, ht'⟩, hgreat⟩ := Set.exists_max_image (endpoints ∩ reachable) id (Set.Finite.inter_of_left hf reachable) ⟨0, by simp [endpoints], hz⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := by
    rcases mem_insert_iff.mp ht with rfl | ⟨j, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact (hr j).1.2
  rcases htI.2.eq_or_lt with rfl | ht1
  · exact ht'
  have hnear (j : ι) : ∀ᶠ u in 𝓝 t, u ∈ S j ∩ Icc 0 1 → t ∈ S j ∩ Icc 0 1 := by
    by_cases hj : t ∈ S j ∩ Icc (0 : ℝ) 1
    · exact Eventually.of_forall fun _ _ => hj
    · filter_upwards [(hc j).isOpen_compl.mem_nhds (show t ∈ (S j ∩ Icc 0 1)ᶜ from hj)]
        with u hu hus using (hu hus).elim
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr hnear)
  obtain ⟨u, htu, hu⟩ := exists_between (lt_min (lt_add_of_pos_right t hd) ht1)
  have huI : u ∈ Icc (0 : ℝ) 1 := ⟨htI.1.trans htu.le, (hu.trans_le (min_le_right _ _)).le⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover huI)
  have huBall : u ∈ Metric.ball t d := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr htu)]
    linarith [hu.trans_le (min_le_left _ _)]
  have hjt := hball huBall j ⟨hj, huI⟩
  let j' : J := ⟨j, ⟨u, hj, huI⟩⟩
  have htr : t < r j' := htu.trans_le ((hr j').2 ⟨hj, huI⟩)
  have hrReach : r j' ∈ reachable := by
    obtain ⟨k, p, hp0, hpt, hmono, hstep⟩ := ht'
    refine ⟨k + 1, Fin.snoc p (r j'), ?_, Fin.snoc_last .., ?_, ?_⟩
    · simpa only [Fin.snoc_apply_zero] using hp0
    · apply Fin.monotone_iff_le_succ.mpr
      intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simpa [hpt] using htr.le
      · rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hmono (Fin.castSucc_le_succ i')
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine ⟨j, ?_, ?_⟩
        · simpa [hpt] using hjt.1
        · simpa using (hr j').1.1
      · rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hstep i'
  exact (htr.not_ge (hgreat (r j') ⟨mem_insert_of_mem _ ⟨j', rfl⟩, hrReach⟩)).elim

private theorem finRealChain_le_sum {α : Type*} (D : α → α → ℝ)
    (hself : ∀ a, D a a = 0) (htri : ∀ a b c, D a c ≤ D a b + D b c)
    {k : ℕ} (p : Fin (k + 1) → α) :
    D (p 0) (p (Fin.last k)) ≤ ∑ i : Fin k, D (p i.castSucc) (p i.succ) := by
  induction k with
  | zero => simp [hself, show Fin.last 0 = 0 by rfl]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    refine (htri _ (p (Fin.last k).castSucc) _).trans (add_le_add ?_ ?_)
    · simpa only [Function.comp_apply, Fin.castSucc_zero, Fin.succ_castSucc] using ih (p ∘ Fin.castSucc)
    · simp

private theorem fin_sum_succ_sub_castSucc {k : ℕ} (p : Fin (k + 1) → ℝ) :
    (∑ i : Fin k, (p i.succ - p i.castSucc)) = p (Fin.last k) - p 0 := by
  induction k with
  | zero => simp [show Fin.last 0 = 0 by rfl]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc, ← Function.comp_apply (f := p) (g := Fin.castSucc)]
    rw [ih (p ∘ Fin.castSucc)]
    simp only [Function.comp_apply, Fin.castSucc_zero, Fin.succ_last]
    ring

private theorem lipschitzOnWith_of_finite_closed_cover
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace F]
    [Finite ι] {U : Set E} (hU : Convex ℝ U)
    (S : ι → Set E) (hS : ∀ j, IsClosed (S j))
    (hcover : U ⊆ ⋃ j, S j) {f : E → F} {k : ℝ≥0}
    (hf : ∀ j, LipschitzOnWith k f (S j ∩ U)) :
    LipschitzOnWith k f U := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  let l : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  have hl : Continuous l := l.continuous_of_finiteDimensional
  have hin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : l t ∈ U := by
    apply hU.segment_subset hx hy
    rw [segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩
  let T (j : ι) := l ⁻¹' S j
  have hc (j : ι) : IsClosed (T j ∩ Icc 0 1) :=
    ((hS j).preimage hl).inter isClosed_Icc
  have htcover : Icc 0 1 ⊆ ⋃ j, T j := by
    intro t ht
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover (hin t ht))
    exact mem_iUnion.mpr ⟨j, hj⟩
  obtain ⟨N, p, hp0, hp1, hmono, hp⟩ := closedCover_chain T hc htcover
  have hpI (i : Fin (N + 1)) : p i ∈ Icc (0 : ℝ) 1 :=
    ⟨hp0 ▸ hmono (Fin.zero_le i), hp1 ▸ hmono (Fin.le_last i)⟩
  have hbound (i : Fin N) :
      dist (f (l (p i.castSucc))) (f (l (p i.succ))) ≤
        (k : ℝ) * ((p i.succ - p i.castSucc) * dist x y) := by
    obtain ⟨j, hleft, hright⟩ := hp i
    have heq : dist (l (p i.castSucc)) (l (p i.succ)) =
        (p i.succ - p i.castSucc) * dist x y := by
      dsimp [l]
      rw [dist_lineMap_lineMap, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (hmono (Fin.castSucc_le_succ i)))]
    rw [← heq]
    exact (hf j).dist_le_mul _ ⟨hleft, hin _ (hpI _)⟩ _ ⟨hright, hin _ (hpI _)⟩
  calc
    dist (f x) (f y)
        ≤ ∑ i : Fin N, dist (f (l (p i.castSucc))) (f (l (p i.succ))) := by
      have hh := finRealChain_le_sum dist dist_self dist_triangle (fun i => f (l (p i)))
      simpa [l, hp0, hp1] using hh
    _ ≤ ∑ i : Fin N, (k : ℝ) * ((p i.succ - p i.castSucc) * dist x y) :=
      Finset.sum_le_sum (fun i _ => hbound i)
    _ = (k : ℝ) * dist x y := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, fin_sum_succ_sub_castSucc, hp0, hp1, sub_zero, one_mul]

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem injOn_of_lipschitzOnWith_error
    {S : Set E} {f : E → E} {k : ℝ≥0} (hk : k < 1)
    (h : LipschitzOnWith k (fun x => f x - x) S) :
    InjOn f S := by
  intro x hx y hy hxy
  have hh := h.dist_le_mul x hx y hy
  rw [hxy, dist_eq_norm] at hh
  have hh' : dist x y ≤ (k : ℝ) * dist x y := by
    convert hh using 1
    rw [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
  by_contra hne
  have hd := dist_pos.mpr hne
  have hk' : (k : ℝ) < 1 := by exact_mod_cast hk
  nlinarith

private theorem closedBall_subset_image_of_lipschitzOnWith_error
    {f : E → E} {k : ℝ≥0} (hk : k < 1) {x : E} {r : ℝ} (hr : 0 ≤ r)
    (h : LipschitzOnWith k (fun x => f x - x) (Metric.closedBall x r)) :
    Metric.closedBall (f x) ((1 - k) * r) ⊆ f '' Metric.closedBall x r := by
  intro v hv
  let D (z : E) := f z - z
  let ψ (z : E) := v - f x + x - (D z - D x)
  have hx : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr
  have hmap : MapsTo ψ (Metric.closedBall x r) (Metric.closedBall x r) := by
    intro z hz
    have hd := h.dist_le_mul z hz x hx
    change dist (D z) (D x) ≤ _ at hd
    rw [dist_eq_norm] at hd
    rw [Metric.mem_closedBall, dist_eq_norm] at hv hz ⊢
    rw [dist_eq_norm] at hd
    have hψ : ψ z - x = (v - f x) - (D z - D x) := by dsimp [ψ]; abel
    rw [hψ]
    apply (norm_sub_le _ _).trans
    have hh := add_le_add hv (hd.trans (mul_le_mul_of_nonneg_left hz k.coe_nonneg))
    linarith
  have hcontract : ContractingWith k (hmap.restrict ψ _ _) := by
    refine ⟨hk, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    change dist (ψ a) (ψ b) ≤ (k : ℝ) * dist a.val b.val
    have heq : dist (ψ a) (ψ b) = dist (D a) (D b) := by
      rw [dist_eq_norm, dist_eq_norm]
      have hh : ψ a - ψ b = -(D a - D b) := by dsimp [ψ]; abel
      rw [hh, norm_neg]
    rw [heq]
    exact h.dist_le_mul _ a.property _ b.property
  obtain ⟨z, hz, hfixed, -⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmap hcontract hx (edist_ne_top _ _)
  refine ⟨z, hz, ?_⟩
  change ψ z = z at hfixed
  apply sub_eq_zero.mp
  calc
    f z - v = z - ψ z := by dsimp [ψ, D]; abel
    _ = 0 := by rw [hfixed, sub_self]
end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem fderiv_injective_of_norm_sub_id_lt_one {g : E → E} {x : E}
    (h : ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ E‖ < 1) :
    Function.Injective (fderiv ℝ g x) := by
  let A := fderiv ℝ g x
  let L := A - ContinuousLinearMap.id ℝ E
  apply (LinearMap.ker_eq_bot.mp _ : Function.Injective A.toLinearMap)
  apply le_antisymm _ bot_le
  intro v hv
  change A v = 0 at hv
  change v = 0
  have heq : L v = -v := by simp [L, hv]
  have hle := L.le_opNorm v
  rw [heq, norm_neg] at hle
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  exact (not_lt_of_ge hle) (by simpa [L, A] using mul_lt_mul_of_pos_right h hp)

private theorem nearIdentity_on_convex_piece
    {g F : E → E} {S : Set E} (hS : Convex ℝ S) (hg : EqOn g F S) {k : ℝ≥0}
    (hF : ∀ x ∈ S, DifferentiableAt ℝ F x)
    (hD : ∀ x ∈ S, ‖fderiv ℝ F x - ContinuousLinearMap.id ℝ E‖ ≤ k) :
    LipschitzOnWith k (fun x => g x - x) S := by
  have hdiff (x : E) (hx : x ∈ S) : DifferentiableAt ℝ (fun y => F y - y) x :=
    (hF x hx).sub differentiableAt_id
  have hLip : LipschitzOnWith k (fun y => F y - y) S := by
    refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le hdiff (fun x hx => ?_) hS
    change ‖fderiv ℝ (F - id) x‖ ≤ (k : ℝ)
    rw [fderiv_sub (hF x hx) differentiableAt_id, fderiv_id]
    exact hD x hx
  intro x hx y hy
  dsimp
  rw [hg hx, hg hy]
  exact hLip hx hy

private theorem nearIdentity_on_closedBall_of_pieces
    {ι : Type*} [Finite ι] {x : E} {r : ℝ} (hr : 0 < r)
    (U : ι → Set E) (hclosed : ∀ i, IsClosed (U i)) (hcv : ∀ i, Convex ℝ (U i))
    (hcover : Metric.closedBall x r ⊆ ⋃ i, U i)
    {g : E → E} (F : ι → E → E) {k : ℝ≥0} (hk : k < 1)
    (hagree : ∀ i, EqOn g (F i) (U i ∩ Metric.closedBall x r))
    (hF : ∀ i, ∀ y ∈ U i ∩ Metric.closedBall x r, DifferentiableAt ℝ (F i) y)
    (hD : ∀ i, ∀ y ∈ U i ∩ Metric.closedBall x r,
      ‖fderiv ℝ (F i) y - ContinuousLinearMap.id ℝ E‖ ≤ k) :
    InjOn g (Metric.closedBall x r) ∧
    Metric.closedBall (g x) ((1 - k) * r) ⊆ g '' Metric.closedBall x r ∧
    ∀ i, ∀ y ∈ U i ∩ Metric.closedBall x r, Function.Injective (fderiv ℝ (F i) y) := by
  have hball := convex_closedBall x r
  have hLip := lipschitzOnWith_of_finite_closed_cover hball U hclosed hcover
    (fun i => nearIdentity_on_convex_piece ((hcv i).inter hball) (hagree i) (hF i) (hD i))
  have hk' : (k : ℝ) < 1 := by exact_mod_cast hk
  exact ⟨injOn_of_lipschitzOnWith_error hk hLip,
    closedBall_subset_image_of_lipschitzOnWith_error hk hr.le hLip,
    fun i y hy => fderiv_injective_of_norm_sub_id_lt_one ((hD i y hy).trans_lt hk')⟩

end

section
variable {d n : ℕ}

private theorem local_projected_pieces
    {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} [Finite ι] (s : ι → K.faces)
    (P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (B : ι → EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hB : ∀ i, ∀ v ∈ (s i).val, B i (P v) = v)
    (hinter : ∀ i j, P '' convexHull ℝ ((s i).val : Set _) ∩
      P '' convexHull ℝ ((s j).val : Set _) ⊆
      P '' convexHull ℝ (((s i).val : Set _) ∩ ((s j).val : Set _))) :
    ∃ b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d),
      ∀ i, ∀ x ∈ P '' convexHull ℝ ((s i).val : Set _),
        b x = B i x ∧ b x ∈ convexHull ℝ ((s i).val : Set _) ∧ P (b x) = x := by
  classical
  let U (i : ι) := P '' convexHull ℝ ((s i).val : Set _)
  have hleft (i : ι) : EqOn ((B i).comp P) (AffineMap.id ℝ _) (convexHull ℝ ((s i).val : Set _)) :=
    fun _ hx => AffineMap.eqOn_affineSpan (f := (B i).comp P) (g := AffineMap.id ℝ _)
      (hB i) (convexHull_subset_affineSpan _ hx)
  let b (x : EuclideanSpace ℝ (Fin n)) :=
    if hx : ∃ i, x ∈ U i then B hx.choose x else 0
  refine ⟨b, fun i x hx => ?_⟩
  have he : ∃ j, x ∈ U j := ⟨i, hx⟩
  have hchoose : x ∈ U he.choose := he.choose_spec
  obtain ⟨z, hz, rfl⟩ := hinter he.choose i ⟨hchoose, hx⟩
  have hzi : z ∈ convexHull ℝ ((s i).val : Set _) := convexHull_mono inter_subset_right hz
  have hzj : z ∈ convexHull ℝ ((s he.choose).val : Set _) :=
    convexHull_mono inter_subset_left hz
  have eq_i : B i (P z) = z := hleft i hzi
  have eq_j : B he.choose (P z) = z := hleft he.choose hzj
  simp only [b, dif_pos he, eq_i, eq_j, hzi, and_self]

set_option maxHeartbeats 600000 in
private theorem local_fiber_of_projected_pieces
    {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))}
    {M : Type*} (f : K.space → M) (p : M)
    {ι : Type*} [Finite ι] (s : ι → K.faces)
    (P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (B : ι → EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hB : ∀ i, ∀ v ∈ (s i).val, B i (P v) = v)
    (hinter : ∀ i j, P '' convexHull ℝ ((s i).val : Set _) ∩
      P '' convexHull ℝ ((s j).val : Set _) ⊆
      P '' convexHull ℝ (((s i).val : Set _) ∩ ((s j).val : Set _)))
    {r : ℝ} (hr : 0 < r)
    (hcover : Metric.closedBall 0 r ⊆ ⋃ i, P '' convexHull ℝ ((s i).val : Set _))
    (hpre : ∀ q, f q = p → ∃ i, q.val ∈ convexHull ℝ ((s i).val : Set _) ∧
      P q.val ∈ Metric.closedBall 0 r)
    (a : M → EuclideanSpace ℝ (Fin n)) (ha : a p = 0)
    (hcenter : ∀ q, P q.val ∈ Metric.closedBall 0 r →
      (∃ i, q.val ∈ convexHull ℝ ((s i).val : Set _)) → a (f q) = 0 → f q = p)
    (F : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {k : ℝ≥0} (hk : k < 1)
    (hform : ∀ i (q : K.space), q.val ∈ convexHull ℝ ((s i).val : Set _) →
      a (f q) = F i (P q.val))
    (hzero : ∀ i, (0 : EuclideanSpace ℝ (Fin n)) ∈ P '' convexHull ℝ ((s i).val : Set _) →
      dist 0 (F i 0) ≤ (1 - k) * r)
    (hderiv : ∀ i, ∀ x ∈ (P '' convexHull ℝ ((s i).val : Set _)) ∩ Metric.closedBall 0 r,
      DifferentiableAt ℝ (F i) x ∧
        ‖fderiv ℝ (F i) x - ContinuousLinearMap.id ℝ _‖ ≤ k) :
    ∃! q : K.space, f q = p := by
  classical
  let U (i : ι) := P '' convexHull ℝ ((s i).val : Set _)
  obtain ⟨b, hb⟩ := local_projected_pieces s P B hB hinter
  have hspace {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ⋃ i, U i) : b x ∈ K.space := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact K.convexHull_subset_space (s i).property (hb i x hi).2.1
  let g (x : EuclideanSpace ℝ (Fin n)) :=
    if hx : x ∈ ⋃ i, U i then a (f ⟨b x, hspace hx⟩) else 0
  have hG (i : ι) : EqOn g (F i) (U i ∩ Metric.closedBall 0 r) := by
    intro x hx
    have hu : x ∈ ⋃ i, U i := mem_iUnion.mpr ⟨i, hx.1⟩
    simp only [g, dif_pos hu]
    rw [hform i _ (hb i x hx.1).2.1]
    rw [(hb i x hx.1).2.2]
  have hc (i : ι) : IsClosed (U i) :=
    ((s i).val.finite_toSet.isCompact_convexHull ℝ |>.image
      P.continuous_of_finiteDimensional).isClosed
  have hv (i : ι) : Convex ℝ (U i) := (convex_convexHull ℝ _).affine_image P
  obtain ⟨hinj, himg, -⟩ := nearIdentity_on_closedBall_of_pieces hr U hc hv hcover F hk
    hG (fun i x hx => (hderiv i x hx).1) (fun i x hx => (hderiv i x hx).2)
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall 0 r := Metric.mem_closedBall_self hr.le
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover h0)
  have hgoal : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall (g 0) ((1 - k) * r) := by
    rw [hG i ⟨hi, h0⟩]
    exact hzero i hi
  obtain ⟨x, hx, hgx⟩ := himg hgoal
  have hu : x ∈ ⋃ i, U i := hcover hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hu
  let q : K.space := ⟨b x, hspace hu⟩
  have hqval : P q.val = x := (hb j x hj).2.2
  have hq : f q = p := hcenter q (hqval.symm ▸ hx) ⟨j, (hb j x hj).2.1⟩
    (by change a (f ⟨b x, hspace hu⟩) = 0; simpa only [g, dif_pos hu] using hgx)
  refine ⟨q, hq, fun y hy => ?_⟩
  obtain ⟨i, hiy, hyb⟩ := hpre y hy
  have hyi : P y.val ∈ U i := ⟨y.val, hiy, rfl⟩
  have hgpy : g (P y.val) = 0 := (hG i ⟨hyi, hyb⟩).trans ((hform i y hiy).symm.trans
    ((congrArg a hy).trans ha))
  have heq : P y.val = x := hinj hyb hx (hgpy.trans hgx.symm)
  have hleft : B i (P y.val) = y.val :=
    AffineMap.eqOn_affineSpan (f := (B i).comp P) (g := AffineMap.id ℝ _)
      (hB i) (convexHull_subset_affineSpan _ hiy)
  apply Subtype.ext
  exact hleft.symm.trans ((hb i _ hyi).1.symm.trans (congrArg b heq))

end

private theorem homeomorph_of_finite_complex {d : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M]
    (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))) (hK : K.faces.Finite)
    (f : K.space → M) (hf : Continuous f) (hb : Function.Bijective f) :
    ∃ F : K.space ≃ₜ M, (F : K.space → M) = f := by
  have heq : K.space = ⋃ s ∈ K.faces, convexHull ℝ (s : Set _) := by
    ext x
    rw [SimplicialComplex.mem_space_iff, mem_iUnion₂]
    constructor
    · rintro ⟨s, hs, hx⟩
      exact ⟨s, hs, hx⟩
    · rintro ⟨s, hs, hx⟩
      exact ⟨s, hs, hx⟩
  have hc : IsCompact K.space := by
    rw [heq]
    exact hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  letI : CompactSpace K.space := isCompact_iff_compactSpace.mp hc
  let E := Equiv.ofBijective f hb
  exact ⟨E.toHomeomorphOfContinuousClosed hf hf.isClosedMap, rfl⟩

set_option maxHeartbeats 500000 in
private theorem immersiveSimplexCharts_of_projected_deriv {n d m : ℕ} {M : Type*}
    [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin d)} (he : ContMDiff (𝓡 n) (𝓡 d) ∞ e)
    {R : EuclideanSpace ℝ (Fin d) → M} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hR : ContMDiffOn (𝓡 d) (𝓡 n) 1 R U)
    {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))} (f : K.space ≃ₜ M)
    (A : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hA : MapsTo A K.space U) (hf : ∀ p : K.space, f p = R (A p.val))
    (hDeriv : ∀ s ∈ K.faces, ∀ p : K.space, p.val ∈ convexHull ℝ (s : Set _) →
      ∃ P : EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] EuclideanSpace ℝ (Fin n),
        Function.Injective ((fderiv ℝ (P ∘ e ∘ R ∘ A) p.val).comp (affineSpan ℝ
          (s : Set (EuclideanSpace ℝ (Fin m)))).direction.subtypeL)) :
    ImmersiveSimplexCharts (n := n) K f := by
  intro s hs p hp
  let φ := extChartAt (𝓡 n) (f p)
  let F := φ ∘ R ∘ A
  let A' : EuclideanSpace ℝ (Fin m) →ᴬ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ⟨A, A.continuous_of_finiteDimensional⟩
  have hAp := hA p.property
  have hRp : ContMDiffAt (𝓡 d) (𝓡 n) 1 R (A p.val) :=
    (hR _ hAp).contMDiffAt (hU.mem_nhds hAp)
  have hpsrc : R (A p.val) ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (f p)).source := by
    rw [← hf p]
    exact mem_chart_source _ _
  have hF : ContDiffAt ℝ 1 F p.val := by
    have hh := (contMDiffAt_iff_target_of_mem_source (I := 𝓡 d) (I' := 𝓡 n) hpsrc).mp hRp
    have hφR : ContDiffAt ℝ 1 (φ ∘ R) (A p.val) := hh.2.contDiffAt
    exact hφR.comp _ A'.contDiff.contDiffAt
  obtain ⟨P, hP⟩ := hDeriv s hs p hp
  have hsrc : R (A p.val) ∈ φ.source := by rw [← hf p]; exact mem_extChartAt_source _
  have hcoord : F p.val ∈ φ.target := φ.map_source hsrc
  have hg : ContDiffAt ℝ 1 (P ∘ e ∘ φ.symm) (F p.val) := by
    have hψ : ContMDiffAt (𝓡 n) (𝓡 n) ∞ φ.symm (F p.val) :=
      (contMDiffWithinAt_extChartAt_symm_target (f p) hcoord).contMDiffAt
        ((isOpen_extChartAt_target (f p)).mem_nhds hcoord)
    have he' := (he.contMDiffAt.comp _ hψ).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    exact P.contDiff.contDiffAt.comp _ he'
  have hEq : ((P ∘ e ∘ φ.symm) ∘ F) =ᶠ[𝓝 p.val] P ∘ e ∘ R ∘ A := by
    have hcont : ContinuousAt (R ∘ A) p.val := hRp.continuousAt.comp A'.continuous.continuousAt
    filter_upwards [hcont ((isOpen_extChartAt_source (f p)).mem_nhds hsrc)] with x hx
    change P (e (φ.symm (φ (R (A x))))) = P (e (R (A x)))
    exact congrArg (fun y => P (e y)) (φ.left_inv hx)
  have hchain := (hg.differentiableAt one_ne_zero).hasFDerivAt.comp p.val
    (hF.differentiableAt one_ne_zero).hasFDerivAt
  have hde := (hchain.congr_of_eventuallyEq hEq.symm).fderiv
  refine ⟨F, hF, ?_, Eventually.of_forall fun q _ => ?_⟩
  · intro u v huv
    apply hP
    rw [hde]
    exact congrArg (fderiv ℝ (P ∘ e ∘ φ.symm) (F p.val)) huv
  · change extChartAt (𝓡 n) (f p) (f q) = φ (R (A q.val))
    rw [← hf q]


set_option maxHeartbeats 4500000 in
private theorem smoothTriangulation_pos {n : ℕ} (_hn : 0 < n) (M : Type*) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [Nonempty M] :
    ∃ (m : ℕ) (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))),
      K.faces.Finite ∧
      ∃ f : K.space ≃ₜ M, ImmersiveSimplexCharts (n := n) K f := by
  obtain ⟨d, e, he, hE, hI⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  obtain ⟨R, U, hleft, hU, heU, hsmooth, hR, hRdiff⟩ :=
    exists_open_smooth_nearest_retraction he hE hI
  have hrange : EqOn (e ∘ R) id (range e) := by
    rintro _ ⟨x, rfl⟩
    exact congrArg e (hleft x)
  have hcharts (ε : ℝ) (hε : 0 < ε) :=
    uniform_graphChart_of_embedding he hE hI hRdiff hrange hε
  have hcompact : IsCompact (range e) := isCompact_range he.continuous
  obtain ⟨δ, hδ, hδU⟩ := hcompact.exists_cthickening_subset_open hU heU
  have hball (p : M) : Metric.closedBall (e p) δ ⊆ U := by
    apply Subset.trans _ hδU
    rw [hcompact.cthickening_eq_biUnion_closedBall hδ.le]
    intro z hz
    exact mem_iUnion₂.mpr ⟨e p, mem_range_self p, hz⟩
  have hRet : ContDiffOn ℝ 1 (e ∘ R) U := by
    exact ((he.of_le (WithTop.coe_le_coe.mpr le_top : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp_contMDiffOn
      hsmooth).contDiffOn
  obtain ⟨D₀, hD₀⟩ := ((hcompact.cthickening (r := δ)).image_of_continuousOn
    (((hRet.continuousOn_fderiv_of_isOpen hU le_rfl).norm).mono hδU)).bddAbove
  let D := max 1 D₀
  have hDpos : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hD (p : M) (z) (hz : z ∈ Metric.closedBall (e p) δ) :
      ‖fderiv ℝ (e ∘ R) z‖ ≤ D := by
    apply le_trans _ (le_max_right _ _)
    apply hD₀
    exact mem_image_of_mem _ (Metric.mem_cthickening_of_dist_le z (e p) δ (range e)
      (mem_range_self p) (Metric.mem_closedBall.mp hz))
  have hnear (z) (p : M) : dist (e (R z)) (e p) ≤ 2 * dist z (e p) := by
    have h := (dist_triangle (e (R z)) z (e p)).trans (add_le_add (hR z p) le_rfl)
    rwa [dist_comm (e p) z, ← two_mul] at h
  classical
  letI : Nonempty (Fin n) := ⟨⟨0, _hn⟩⟩
  let E := EuclideanSpace ℝ (Fin n)
  let F := EuclideanSpace ℝ (Fin d)
  have hdim : Module.finrank ℝ E = n := by simp [E]
  obtain ⟨t, ht, η, hη, hdistort, hperturb⟩ :=
    exists_localGramMargin_perturbation (E := E) (F := F) hdim 100 (by norm_num)
  let k₀ : Fin (n + 1) := ⟨n - 1, by omega⟩
  let k₁ : Fin (n + 1) := Fin.last n
  let τ := min (t k₀ / 2) (t k₁ / 2)
  have hτ : 0 < τ := lt_min (half_pos (ht k₀)) (half_pos (ht k₁))
  obtain ⟨θ, hθ, htransfer⟩ := local_emptySphereCell_transfer (E := E) (ι := Fin n)
    (by simp [hdim]) 30 τ hτ
  obtain ⟨C, hC, hcoord⟩ := uniform_coordCLM_bound (E := E) (ι := Fin n) 30 τ hτ
  let cap := 1 / (2 * (1 + D * (12 * C)))
  have hcap : 0 < cap := by dsimp [cap]; positivity
  let ε : ℝ≥0 := ⟨min (1 / 100 : ℝ) (min (min η θ / 200000) cap), by positivity⟩
  have hε : 0 < (ε : ℝ) :=
    lt_min (by norm_num) (lt_min (div_pos (lt_min hη hθ) (by norm_num)) hcap)
  have hεle : (ε : ℝ) ≤ 1 / 100 := min_le_left _ _
  have hεsmall : (ε : ℝ) ≤ min η θ / 200000 := (min_le_right _ _).trans (min_le_left _ _)
  have hεcap : (ε : ℝ) ≤ cap := (min_le_right _ _).trans (min_le_right _ _)
  have hεDC : (ε : ℝ) + D * ((ε : ℝ) * 12 * C) ≤ 1 / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * (1 + D * (12 * C)) by positivity)).mp hεcap
    linarith only [h]
  have hεη : 2 * (ε : ℝ) * (2 * (100 + 1)) ^ 2 < η := by
    have h0 := hεsmall
    have h := h0.trans (div_le_div_of_nonneg_right (min_le_left η θ) (by norm_num : 0 ≤ (200000 : ℝ)))
    norm_num
    linarith only [h, hη]
  obtain ⟨ρ, hρ, hG⟩ := hcharts ε hε
  let σ : ℝ≥0 := ⟨min δ ρ / 102, by positivity⟩
  have hσ : 0 < (σ : ℝ) := div_pos (lt_min hδ hρ) (by norm_num)
  have hσρ : 101 * (σ : ℝ) ≤ ρ := by
    have h := min_le_right δ ρ
    change 101 * (min δ ρ / 102) ≤ ρ
    linarith
  have hσδ : 101 * (σ : ℝ) ≤ δ := by
    have h := min_le_left δ ρ
    change 101 * (min δ ρ / 102) ≤ δ
    linarith
  obtain ⟨T, hT, hsep, hcover⟩ := exists_finite_separated_cover hcompact (σ / 2)
    (div_pos (show 0 < σ by exact_mod_cast hσ) (by norm_num))
  have heq : 2 * (σ / 2) = σ := by
    apply NNReal.eq
    push_cast
    ring
  have hcoe : (2 : ℝ≥0∞) * ((σ / 2 : ℝ≥0) : ℝ≥0∞) = (σ : ℝ≥0∞) := by
    exact_mod_cast heq
  rw [hcoe] at hsep
  rw [heq] at hcover
  have hsep' (a : F) (ha : a ∈ T) (b : F) (hb : b ∈ T) (hab : a ≠ b) :
      (σ : ℝ) ≤ dist a b := by
    have hh := hsep ha hb hab
    change (σ : ℝ≥0∞) < edist a b at hh
    rw [edist_nndist] at hh
    have h := ENNReal.coe_le_coe.mp hh.le
    exact_mod_cast h
  obtain ⟨v, hv, hmargin⟩ := hperturb hσ (range e) T hT hsep' (by
    intro a ha
    obtain ⟨p, rfl⟩ := hT ha
    obtain ⟨G⟩ := hG p
    exact graphChart_local_perturbation G hσ (by norm_num) (by simpa only [show (100 : ℝ) + 1 = 101 by norm_num] using hσρ)
      (hεle.trans (by norm_num)) hεη)
  have hvcover (z : F) (hz : z ∈ range e) :
      ∃ i : T, dist z (v i) ≤ (5 / 4 : ℝ) * σ := by
    obtain ⟨a, ha, hza⟩ := hcover hz
    change edist z a ≤ (σ : ℝ≥0∞) at hza
    rw [edist_dist] at hza
    have hza' : dist z a ≤ (σ : ℝ) := by exact_mod_cast hza
    refine ⟨⟨a, ha⟩, (dist_triangle z a (v a)).trans ?_⟩
    have h := (hv a ha).2
    rw [dist_comm] at h
    linarith
  let G (p : M) := (hG p).some
  let P (p : M) (i : T) : E := (σ : ℝ)⁻¹ • (G p).proj (v i - e p)
  let S (p : M) : Finset T := Finset.univ.filter fun i => dist (v i) (e p) ≤ 30 * σ
  have hvS (i : T) : v i ∈ range e := (hv i i.property).1
  have hvclose (i : T) : dist (v i) i.val < (σ : ℝ) / 4 := (hv i i.property).2
  have hvInj : Function.Injective (fun i : T => v i) := by
    intro i j hij
    change v i.val = v j.val at hij
    by_contra hne
    have h := hsep' i i.property j j.property (fun h => hne (Subtype.ext h))
    have hh := dist_triangle i.val (v i) j.val
    have heq : dist (v i) j.val = dist (v j) j.val := congrArg (fun z : F => dist z j.val) hij
    rw [dist_comm i.val (v i), heq] at hh
    linarith only [h, hh, hvclose i, hvclose j]
  have hSball (p : M) (i : T) (hi : i ∈ S p) :
      v i ∈ Metric.closedBall (e p) (30 * σ) := (Finset.mem_filter.mp hi).2
  have hSρ (p : M) (i : T) (hi : i ∈ S p) : v i ∈ Metric.closedBall (e p) ρ :=
    Metric.closedBall_subset_closedBall (by linarith only [hσ, hσρ]) (hSball p i hi)
  have hPinj (p : M) : Set.InjOn (P p) (S p : Set T) := by
    intro i hi j hj hh
    apply hvInj
    change v i.val = v j.val
    have heq := congrArg (fun z : E => (σ : ℝ) • z) hh
    simp only [P, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul] at heq
    rw [← (G p).points _ (hSρ p i hi) (hvS i), ← (G p).points _ (hSρ p j hj) (hvS j), heq]
  have hSDense (p : M) (x : E) (hx : x ∈ Metric.closedBall 0 20) :
      ∃ i ∈ S p, dist x (P p i) < 2 := by
    obtain ⟨i, hi, hix⟩ := graphChart_projected_sample_dense (G p) hσ
      (R := 20) (L := 30) (by norm_num) (by linarith only [hσ, hσρ])
      (by linarith only [hεle]) (fun i : T => v i) hvcover x hx
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hix⟩
  have htupleMargin (p : M) (k : Fin (n + 1))
      (q : Option (Option (Fin k.val)) ↪ T) (hq : ∀ i, q i ∈ S p) :
      t k / 2 ≤ |extendMargin (n := n) (P p ∘ q)| := by
    have hpair (i j : Option (Option (Fin k.val))) :
        dist (v (q i)) (v (q j)) ≤ 60 * (σ : ℝ) := by
      have h := dist_triangle (v (q i)) (e p) (v (q j))
      rw [dist_comm (e p) (v (q j))] at h
      linarith only [h, Metric.mem_closedBall.mp (hSball p _ (hq i)),
        Metric.mem_closedBall.mp (hSball p _ (hq j))]
    have hm := hmargin k q (fun i j => by
      have h₁ := dist_triangle (q i).val (v (q i)) (q j).val
      have h₂ := dist_triangle (v (q i)) (v (q j)) (q j).val
      rw [dist_comm (q i).val (v (q i))] at h₁
      linarith only [h₁, h₂, hvclose (q i), hvclose (q j), hpair i j, hσ])
    have hscaled (i j : Option (Option (Fin k.val))) :
        dist (v (q i)) (v (q j)) / (σ : ℝ) ≤ 2 * (100 + 1) :=
      (div_le_iff₀ hσ).mpr (by linarith only [hpair i j, hσ])
    have hdiff := hdistort k (P p ∘ q) (fun i => (σ : ℝ)⁻¹ • v (q i)) (fun i j => by
        apply pow_le_pow_left₀ dist_nonneg _ 2
        exact (graphChart_scaled_projection_lipschitz (G p) hσ _ _).trans (hscaled i j))
      (fun i j => by
        rw [dist_scaled hσ]
        exact pow_le_pow_left₀ (div_nonneg dist_nonneg hσ.le) (hscaled i j) 2)
      (fun i j => by
        rw [dist_scaled hσ]
        exact (graphChart_scaled_sqDist_error (G p) hσ (hSρ p _ (hq i)) (hSρ p _ (hq j))
          (hvS _) (hvS _) (hscaled i j)).trans_lt hεη)
    have hh := abs_sub_abs_le_abs_sub
      (extendMargin (n := n) (fun i => (σ : ℝ)⁻¹ • v (q i))) (extendMargin (n := n) (P p ∘ q))
    rw [abs_sub_comm] at hh
    linarith only [hm, hdiff, hh]
  have hgen (p : M) (s : Finset E) (hs : IsEmptySphereCell ((S p).image (P p)) s) :
      AffineIndependent ℝ ((↑) : s → E) := by
    apply emptySphereCell_affineIndependent_of_lifts_generic _ hs
    intro t' ht' hcard
    apply sample_lift_affineIndependent (S p) (P p) _ t' ht' (by simpa only [hdim] using hcard)
    exact fun k q hq => abs_pos.mp ((half_pos (ht k)).trans_le (htupleMargin p k q hq))
  have hcoverCell (p : M) (x : E) (hx : x ∈ Metric.closedBall (0 : E) 10) :
      ∃ s, IsEmptySphereCell ((S p).image (P p)) s ∧
        s.card = n + 1 ∧ x ∈ convexHull ℝ (s : Set E) := by
    have hc := local_full_delaunay_cover ((S p).image (P p)) (x := (0 : E)) (ε := 2) (R := 10)
      (by norm_num) (by norm_num) (fun y hy => by
        obtain ⟨i, hi, hiy⟩ := hSDense p y
          (Metric.closedBall_subset_closedBall (by norm_num) hy)
        exact ⟨P p i, Finset.mem_image_of_mem _ hi, hiy⟩) (hgen p) x hx
    simpa only [hdim] using hc
  -- The two Gram margins control affine independence and the empty-sphere tests.
  have hplain (p : M) (q : Option (Fin n) ↪ T) (hq : ∀ i, q i ∈ S p) :
      τ ≤ |plainMargin (P p ∘ q)| := by
    let a : Option (Fin k₀.val) ≃ Fin n := Fintype.equivOfCardEq (by
      simp only [Fintype.card_option, Fintype.card_fin]
      change n - 1 + 1 = n
      omega)
    have hb : k₀.val < n := by change n - 1 < n; omega
    have hm := htupleMargin p k₀ ((Equiv.optionCongr a).toEmbedding.trans q)
      (fun i => hq ((Equiv.optionCongr a) i))
    rw [extendMargin, if_pos hb] at hm
    change t k₀ / 2 ≤ |plainMargin ((P p ∘ q) ∘ Equiv.optionCongr a)| at hm
    rw [plainMargin_optionCongr] at hm
    exact (min_le_left _ _).trans hm
  have hlift (p : M) (q : Option (Option (Fin n)) ↪ T) (hq : ∀ i, q i ∈ S p) :
      τ ≤ |liftMargin (P p ∘ q)| := by
    have hm := htupleMargin p k₁ q hq
    rw [extendMargin, if_neg (by simp [k₁])] at hm
    exact (min_le_right _ _).trans hm
  have hprojClose (p q : M) {i j : T} (hip : i ∈ S p) (hjp : j ∈ S p)
      (hiq : i ∈ S q) (hjq : j ∈ S q) :
      |dist (P p i) (P p j) ^ 2 - dist (P q i) (P q j) ^ 2| < θ := by
    have hD : dist (v i) (v j) / (σ : ℝ) ≤ 60 := (div_le_iff₀ hσ).mpr (by
      have h := dist_triangle (v i) (e p) (v j)
      rw [dist_comm (e p) (v j)] at h
      linarith only [h, Metric.mem_closedBall.mp (hSball p i hip),
        Metric.mem_closedBall.mp (hSball p j hjp)])
    have hp := graphChart_scaled_sqDist_error (G p) hσ (hSρ p i hip) (hSρ p j hjp)
      (hvS i) (hvS j) hD
    have hq := graphChart_scaled_sqDist_error (G q) hσ (hSρ q i hiq) (hSρ q j hjq)
      (hvS i) (hvS j) hD
    have hεθ : (ε : ℝ) ≤ θ / 200000 :=
      hεsmall.trans (div_le_div_of_nonneg_right (min_le_right η θ) (by norm_num))
    have hh := abs_sub_le (dist (P p i) (P p j) ^ 2)
      ((dist (v i) (v j) / (σ : ℝ)) ^ 2) (dist (P q i) (P q j) ^ 2)
    rw [abs_sub_comm ((dist (v i) (v j) / (σ : ℝ)) ^ 2)] at hh
    change |dist (P p i) (P p j) ^ 2 - (dist (v i) (v j) / (σ : ℝ)) ^ 2| ≤ _ at hp
    change |dist (P q i) (P q j) ^ 2 - (dist (v i) (v j) / (σ : ℝ)) ^ 2| ≤ _ at hq
    linarith only [hh, hp, hq, hεθ, hθ]
  have hsmallS (p : M) {i : T} (hi : dist (v i) (e p) ≤ 12 * (σ : ℝ)) : i ∈ S p :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.trans (by linarith only [hσ])⟩
  have hlocalTransfer (p q : M) (s : Option (Fin n) ↪ T)
      (hp : ∀ i, dist (v (s i)) (e p) ≤ 12 * (σ : ℝ))
      (hq : ∀ i, dist (v (s i)) (e q) ≤ 12 * (σ : ℝ))
      (hc : IsEmptySphereCell ((S p).image (P p)) (Finset.univ.image (P p ∘ s))) :
      IsEmptySphereCell ((S q).image (P q)) (Finset.univ.image (P q ∘ s)) := by
    have hs (i) : s i ∈ S p ∩ S q :=
      Finset.mem_inter.mpr ⟨hsmallS p (hp i), hsmallS q (hq i)⟩
    have hqm : s none ∈ S q := (Finset.mem_inter.mp (hs none)).2
    apply htransfer (S p) (S q) (P p) (P q) s hs (hPinj p) (hPinj q) (ε := 2) (by norm_num)
    · intro j hj hd
      have hd' := graphChart_scaled_projection_dist_upper (G q) hσ (hSρ q j hj)
        (hSρ q _ hqm) (hvS j) (hvS _)
      change dist (v j) (v (s none)) ≤ (1 + (ε : ℝ)) * (σ : ℝ) *
        dist (P q j) (P q (s none)) at hd'
      have hh := mul_le_mul_of_nonneg_right hεle hσ.le
      have hh' := mul_le_mul_of_nonneg_right (show (1 + (ε : ℝ)) * (σ : ℝ) ≤
        (101 / 100 : ℝ) * σ by linarith only [hh])
        (dist_nonneg (x := P q j) (y := P q (s none)))
      have hb := mul_le_mul_of_nonneg_left hd.le
        (show 0 ≤ (101 / 100 : ℝ) * σ by positivity)
      have htri := dist_triangle (v j) (v (s none)) (e p)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        linarith only [hd', hh', hb, htri, hp none, hσ]⟩
    · intro y hy
      apply hSDense q
      have hn := graphChart_coord_norm_le (G q) hσ (Metric.mem_closedBall.mpr (hq none))
      have ht := dist_triangle y (P q (s none)) (0 : E)
      rw [dist_zero_right (P q (s none))] at ht
      exact Metric.mem_closedBall.mpr (by linarith only [ht, hn, Metric.mem_closedBall.mp hy])
    · intro i
      exact graphChart_coord_norm_le (G p) hσ (hSball p _ (hsmallS p (hp i)))
    · exact hplain p s (fun i => hsmallS p (hp i))
    · exact abs_pos.mp (hτ.trans_le (hplain q s (fun i => hsmallS q (hq i))))
    · intro j hj hjs
      let u : Option (Option (Fin n)) ↪ T := ⟨withProbe s j, by
        intro i k hik
        cases i with
        | none =>
          cases k with
          | none => rfl
          | some k =>
            cases k with
            | none => exact False.elim (hjs ⟨none, hik⟩)
            | some k => exact congrArg (Option.map some) (s.injective hik)
        | some i =>
          cases k with
          | none =>
            cases i with
            | none => exact False.elim (hjs ⟨none, hik.symm⟩)
            | some i => exact congrArg (Option.map some) (s.injective hik)
          | some k =>
            cases i with
            | none =>
              cases k with
              | none => rfl
              | some k => exact False.elim (hjs ⟨some k, hik.symm⟩)
            | some i =>
              cases k with
              | none => exact False.elim (hjs ⟨some i, hik⟩)
              | some k => exact congrArg (Option.map some) (s.injective hik)⟩
      have hu (i) : u i ∈ S p ∩ S q := by
        rcases i with _ | (_ | i)
        · exact hs none
        · exact hj
        · exact hs (some i)
      have he (a : M) : withProbe (P a ∘ s) (P a j) = P a ∘ u := by
        funext i
        rcases i with _ | (_ | i) <;> rfl
      refine ⟨graphChart_coord_norm_le (G p) hσ (hSball p j (Finset.mem_inter.mp hj).1),
        ?_, ?_⟩
      · rw [show (fun i k => dist (withProbe (P p ∘ s) (P p j) i)
            (withProbe (P p ∘ s) (P p j) k) ^ 2) =
          (fun i k => dist ((P p ∘ u) i) ((P p ∘ u) k) ^ 2) by rw [he]]
        exact hlift p u (fun i => (Finset.mem_inter.mp (hu i)).1)
      · rw [he p, he q]
        intro i k
        exact hprojClose p q (Finset.mem_inter.mp (hu i)).1 (Finset.mem_inter.mp (hu k)).1
          (Finset.mem_inter.mp (hu i)).2 (Finset.mem_inter.mp (hu k)).2
    · exact hc
  -- A cell has a local empty-sphere witness and bounded ambient diameter.
  let Cell := Option (Fin n) ↪ T
  let vertices (s : Cell) : Finset F := Finset.univ.image ((fun i => v (s i)))
  let points (p : M) (s : Cell) : Finset E := Finset.univ.image (P p ∘ s)
  let Near (p : M) (s : Cell) := ∀ i, dist (v (s i)) (e p) ≤ 12 * (σ : ℝ)
  let CellAt (p : M) (s : Cell) := IsEmptySphereCell ((S p).image (P p)) (points p s)
  let Good (s : Cell) := (∀ i j, dist (v (s i)) (v (s j)) ≤ 5 * (σ : ℝ)) ∧
    ∃ p, Near p s ∧ CellAt p s
  let pr (p : M) : F →ᵃ[ℝ] E := ((σ : ℝ)⁻¹ • (G p).proj.toLinearMap).toAffineMap.comp
    (AffineMap.id ℝ F - AffineMap.const ℝ F (e p))
  have hpr (p : M) (x : F) : pr p x = (σ : ℝ)⁻¹ • (G p).proj (x - e p) := rfl
  have hprv (p : M) (i : T) : pr p (v i) = P p i := rfl
  have hvertex (s : Cell) (i : Option (Fin n)) : v (s i) ∈ vertices s :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hpoint (p : M) (s : Cell) (i : Option (Fin n)) : P p (s i) ∈ points p s :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have himage (p : M) (s : Cell) : (vertices s).image (pr p) = points p s := by
    rw [Finset.image_image]
    rfl
  have hhull (p : M) (s : Cell) : pr p '' convexHull ℝ (vertices s : Set F) =
      convexHull ℝ (points p s : Set E) := by
    rw [AffineMap.image_convexHull, ← Finset.coe_image, himage]
  have hCellAt (p : M) (s : Cell) (hs : Good s) (hp : Near p s) : CellAt p s := by
    obtain ⟨-, q, hq, hc⟩ := hs
    exact hlocalTransfer q p s hq hp hc
  have hCellNear (s : Cell) (hs : Good s) {z : F}
      (hz : z ∈ convexHull ℝ (vertices s : Set F)) (i : Option (Fin n)) :
      dist z (v (s i)) ≤ 5 * (σ : ℝ) := by
    exact Metric.mem_closedBall.mp (convexHull_min (fun x hx => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      exact Metric.mem_closedBall.mpr (hs.1 j i)) (convex_closedBall _ _) hz)
  have hCellBasis (p : M) (s : Cell) (hs : Near p s) :
      ∃ b : AffineBasis (Option (Fin n)) ℝ E, ∀ i, b i = P p (s i) := by
    have hdet := abs_pos.mp (hτ.trans_le (hplain p s (fun i => hsmallS p (hs i))))
    have hi : AffineIndependent ℝ (P p ∘ s) := (distanceGram_ne_zero_iff _).mp hdet
    refine ⟨⟨P p ∘ s, hi, hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr ?_⟩, fun _ => rfl⟩
    simp [hdim]
  let basis (p : M) (s : Cell) (hs : Near p s) := (hCellBasis p s hs).choose
  have hbasis (p : M) (s : Cell) (hs : Near p s) (i : Option (Fin n)) :
      basis p s hs i = P p (s i) := (hCellBasis p s hs).choose_spec i
  have hcoverCells (p : M) (x : E) (hx : x ∈ Metric.closedBall 0 5) :
      ∃ s : Cell, Good s ∧ Near p s ∧ x ∈ convexHull ℝ (points p s : Set E) := by
    obtain ⟨a, ha, haCard, hxa⟩ := hcoverCell p x
      (Metric.closedBall_subset_closedBall (by norm_num) hx)
    let b : Option (Fin n) ≃ a := Fintype.equivOfCardEq (by simp [haCard])
    have hpre (i : a) : ∃ j ∈ S p, P p j = i.val := Finset.mem_image.mp (ha.2.1 i.property)
    choose j hj he using hpre
    have hji : Function.Injective j := fun i k hk =>
      Subtype.ext ((he i).symm.trans ((congrArg (P p) hk).trans (he k)))
    let s : Cell := b.toEmbedding.trans ⟨j, hji⟩
    have hes (i) : P p (s i) = (b i).val := he (b i)
    have hpa : points p s = a := by
      ext y
      constructor
      · intro hy
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hy
        rw [← hi, Function.comp_apply, hes]
        exact (b i).property
      · intro hy
        exact Finset.mem_image.mpr ⟨b.symm ⟨y, hy⟩, Finset.mem_univ _, by
          simp only [Function.comp_apply, hes, b.apply_symm_apply]⟩
    have hloc (y : E) (hy : y ∈ Metric.closedBall x (2 * 2)) :
        ∃ u ∈ (S p).image (P p), dist y u < 2 := by
      have ht := dist_triangle y x (0 : E)
      obtain ⟨i, hi, hdi⟩ := hSDense p y (Metric.mem_closedBall.mpr (by
        linarith only [ht, Metric.mem_closedBall.mp hy, Metric.mem_closedBall.mp hx]))
      exact ⟨P p i, Finset.mem_image_of_mem _ hi, hdi⟩
    have hshort := emptySphereCell_dist_lt_of_mem_convexHull (by norm_num) hloc ha hxa
    have hshort' (i : Option (Fin n)) : dist (P p (s i)) x < 4 := by
      rw [hes]
      simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using hshort _ (b i).property
    have hPzero : (σ : ℝ)⁻¹ • (G p).proj (e p - e p) = 0 := by simp
    have hconst : (1 + (ε : ℝ)) * (σ : ℝ) ≤ (101 / 100 : ℝ) * σ := by
      linarith only [mul_le_mul_of_nonneg_right hεle hσ.le]
    have hnearS : Near p s := by
      intro i
      have hproj := graphChart_scaled_projection_dist_upper (G p) hσ (hSρ p _ (hj (b i)))
        (Metric.mem_closedBall_self hρ.le) (hvS _) (mem_range_self p)
      rw [hPzero] at hproj
      change dist (v (s i)) (e p) ≤ (1 + (ε : ℝ)) * (σ : ℝ) * dist (P p (s i)) 0 at hproj
      have hdist : dist (P p (s i)) 0 ≤ 9 := (dist_triangle _ x _).trans
        (by linarith only [hshort' i, Metric.mem_closedBall.mp hx])
      linarith only [hproj, mul_le_mul_of_nonneg_right hconst (dist_nonneg (x := P p (s i)) (y := 0)),
        mul_le_mul_of_nonneg_left hdist (show 0 ≤ (101 / 100 : ℝ) * σ by positivity), hσ]
    refine ⟨s, ⟨?_, p, hnearS, ?_⟩, hnearS, ?_⟩
    · intro i k
      have hproj := graphChart_scaled_projection_dist_upper (G p) hσ
        (hSρ p _ (hj (b i))) (hSρ p _ (hj (b k))) (hvS _) (hvS _)
      change dist (v (s i)) (v (s k)) ≤ (1 + (ε : ℝ)) * (σ : ℝ) *
        dist (P p (s i)) (P p (s k)) at hproj
      have hsphere : dist (P p (s i)) (P p (s k)) ≤ 4 := by
        obtain ⟨hn, hs, u, r, hu⟩ := ha
        obtain ⟨ρ', hρ', -, hdist⟩ := emptySphereCell_radius_lt_of_dense (by norm_num)
          hloc hn hs hu hxa
        have htr := dist_triangle (P p (s i)) u (P p (s k))
        rw [dist_comm u, hdist _ (hpa ▸ hpoint p s i), hdist _ (hpa ▸ hpoint p s k)] at htr
        linarith only [htr, hρ']
      linarith only [hproj, mul_le_mul_of_nonneg_right hconst (dist_nonneg (x := P p (s i)) (y := P p (s k))),
        mul_le_mul_of_nonneg_left hsphere (show 0 ≤ (101 / 100 : ℝ) * σ by positivity), hσ]
    · change IsEmptySphereCell _ (points p s)
      rwa [hpa]
    · rwa [hpa]
  let lift (p : M) (s : Cell) (hs : Near p s) : E →ᵃ[ℝ] F :=
    interpolationAffine (basis p s hs) ((fun i => v (s i)))
  have hliftVertex (p : M) (s : Cell) (hs : Near p s) (i : Option (Fin n)) :
      lift p s hs (P p (s i)) = v (s i) := by
    rw [← hbasis p s hs i]
    exact interpolationAffine_apply_basis _ _ _
  have hliftLeft (p : M) (s : Cell) (hs : Near p s) :
      EqOn ((lift p s hs).comp (pr p)) (AffineMap.id ℝ F) (affineSpan ℝ (vertices s : Set F)) := by
    apply AffineMap.eqOn_affineSpan
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hliftVertex p s hs i
  have hliftHull (p : M) (s : Cell) (hs : Near p s) {x : E}
      (hx : x ∈ convexHull ℝ (points p s : Set E)) :
      lift p s hs x ∈ convexHull ℝ (vertices s : Set F) ∧ pr p (lift p s hs x) = x := by
    rw [← hhull] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have he := hliftLeft p s hs (convexHull_subset_affineSpan _ hy)
    change lift p s hs (pr p y) = y at he
    rw [he]
    exact ⟨hy, rfl⟩
  have hinter (p : M) (s t : Cell) (hs : Good s) (ht : Good t)
      (hsp : Near p s) (htp : Near p t) :
      convexHull ℝ (points p s : Set E) ∩ convexHull ℝ (points p t : Set E) ⊆
        pr p '' convexHull ℝ ((vertices s : Set F) ∩ (vertices t : Set F)) := by
    obtain ⟨-, hsa, u, r, hu⟩ := hCellAt p s hs hsp
    obtain ⟨-, hta, w, r', hw⟩ := hCellAt p t ht htp
    rw [convexHull_inter_of_empty_spheres (show (points p s : Set E) ⊆ _ from hsa)
      (show (points p t : Set E) ⊆ _ from hta) hu hw, AffineMap.image_convexHull]
    apply convexHull_mono
    intro y hy
    obtain ⟨hy, hy'⟩ := Finset.mem_inter.mp (show y ∈ points p s ∩ points p t from hy)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hy'
    have he : t j = s i := hPinj p (hsmallS p (htp j)) (hsmallS p (hsp i)) hj
    refine ⟨v (s i), ⟨hvertex s i, ?_⟩, hprv p _⟩
    rw [← he]
    exact hvertex t j
  let cells : Set (Finset F) := vertices '' {s | Good s}
  have hInd : ∀ a ∈ cells, AffineIndependent ℝ ((↑) : a → F) := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨-, p, hp, -⟩ := hs
    have hi := (basis p s hp).ind
    have heq : (basis p s hp : Option (Fin n) → E) = (pr p) ∘ (fun i => v (s i)) := funext (hbasis p s hp)
    rw [heq] at hi
    have hr := (hi.of_comp (pr p)).range
    have hset : range (fun i => v (s i)) = (vertices s : Set F) := by
      change range _ = ((Finset.univ.image (fun i : Option (Fin n) => v (s i)) : Finset F) : Set F)
      rw [Finset.coe_image, Finset.coe_univ, image_univ]
    rw [hset] at hr
    exact hr
  -- An ambient intersection places both cells in a chart centered at a vertex.
  have hCompat : ∀ a ∈ cells, ∀ b ∈ cells,
      convexHull ℝ (a : Set F) ∩ convexHull ℝ (b : Set F) ⊆ convexHull ℝ (a ∩ b : Set F) := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ z hz
    obtain ⟨p, hp⟩ := hvS (s none)
    have hsp : Near p s := by
      intro i
      rw [hp]
      exact (hs.1 i none).trans (by linarith only [hσ])
    have htp : Near p t := by
      intro i
      rw [hp]
      have htri := dist_triangle (v (t i)) z (v (s none))
      rw [dist_comm (v (t i)) z] at htri
      linarith only [htri, hCellNear t ht hz.2 i, hCellNear s hs hz.1 none, hσ]
    have hh (u : Cell) (h : z ∈ convexHull ℝ (vertices u : Set F)) :
        pr p z ∈ convexHull ℝ (points p u : Set E) := (hhull p u) ▸ mem_image_of_mem _ h
    obtain ⟨x, hx, hpx⟩ := hinter p s t hs ht hsp htp ⟨hh s hz.1, hh t hz.2⟩
    have hspan := convexHull_subset_affineSpan _
      (convexHull_mono inter_subset_left hx : x ∈ convexHull ℝ (vertices s : Set F))
    have he₁ := hliftLeft p s hsp hspan
    have he₂ := hliftLeft p s hsp (convexHull_subset_affineSpan _ hz.1)
    change lift p s hsp (pr p x) = x at he₁
    change lift p s hsp (pr p z) = z at he₂
    rwa [← he₁, hpx, he₂] at hx
  let K := simplicialComplexOfCells cells hInd hCompat
  have hface (s : Finset F) : s ∈ K.faces ↔ s.Nonempty ∧ ∃ t : Cell, Good t ∧ s ⊆ vertices t := by
    change (∃ a ∈ cells, s ⊆ a) ∧ s ≠ ∅ ↔ _
    rw [Finset.nonempty_iff_ne_empty, and_comm]
    constructor
    · rintro ⟨hn, _, ⟨t, ht, rfl⟩, hsub⟩
      exact ⟨hn, t, ht, hsub⟩
    · rintro ⟨hn, t, ht, hsub⟩
      exact ⟨hn, vertices t, ⟨t, ht, rfl⟩, hsub⟩
  have hKfinite : K.faces.Finite := by
    classical
    apply ((Finset.univ.image (fun i : T => v i)).powerset.finite_toSet).subset
    intro a ha
    obtain ⟨-, s, -, has⟩ := (hface a).mp ha
    apply Finset.mem_powerset.mpr
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (has hx)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (s i))
  have hKcell (s : Cell) (hs : Good s) : vertices s ∈ K.faces :=
    (hface _).mpr ⟨⟨_, hvertex s none⟩, s, hs, Subset.rfl⟩
  have hKspace (z : K.space) : ∃ s : Cell, Good s ∧ z.val ∈ convexHull ℝ (vertices s : Set F) := by
    obtain ⟨a, ha, hz⟩ := SimplicialComplex.mem_space_iff.mp z.property
    obtain ⟨-, s, hs, hsub⟩ := (hface a).mp ha
    exact ⟨s, hs, convexHull_mono hsub hz⟩
  have hNearHull (p : M) (s : Cell) (hs : Near p s) {z : F}
      (hz : z ∈ convexHull ℝ (vertices s : Set F)) : dist z (e p) ≤ 12 * (σ : ℝ) := by
    exact Metric.mem_closedBall.mp (convexHull_min (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact Metric.mem_closedBall.mpr (hs i)) (convex_closedBall _ _) hz)
  have hprZero (p : M) : pr p (e p) = 0 := by simp [hpr]
  -- A point in the fiber over p is close to e p by the nearest-point property.
  have hpre (p : M) (s : Cell) (hs : Good s) {z : F}
      (hz : z ∈ convexHull ℝ (vertices s : Set F)) (hzp : R z = p) :
      Near p s ∧ pr p z ∈ Metric.closedBall 0 5 := by
    have hclose := (hCellNear s hs hz none)
    have hclosest := hR z ((hvS (s none)).choose)
    rw [(hvS (s none)).choose_spec, hzp, dist_comm (e p) z, dist_comm (v (s none)) z] at hclosest
    have h5 := hclosest.trans hclose
    refine ⟨fun i => ?_, ?_⟩
    · have ht := dist_triangle (v (s i)) z (e p)
      rw [dist_comm (v (s i)) z] at ht
      linarith only [ht, hCellNear s hs hz i, h5, hσ]
    · have hh := graphChart_scaled_projection_lipschitz (G p) hσ z (e p)
      change dist (pr p z) (pr p (e p)) ≤ dist z (e p) / (σ : ℝ) at hh
      rw [hprZero] at hh
      exact Metric.mem_closedBall.mpr (hh.trans ((div_le_iff₀ hσ).mpr h5))
  have hVertexErr (p : M) (s : Cell) (hs : Near p s) (i : Option (Fin n)) :
      ‖v (s i) - ((σ : ℝ) • (G p).inclusion (basis p s hs i) + e p)‖ ≤
        (ε : ℝ) * (σ : ℝ) * 12 := by
    have hmem := hSρ p (s i) (hsmallS p (hs i))
    have hi := graphChart_point_error_bound (G p) hρ.le hmem (hvS (s i))
    rw [hbasis p s hs]
    change ‖v (s i) - ((σ : ℝ) • (G p).inclusion
      ((σ : ℝ)⁻¹ • (G p).proj (v (s i) - e p)) + e p)‖ ≤ _
    rw [map_smul, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
    exact hi.trans (by
      have hh := mul_le_mul_of_nonneg_left (hs i) ε.coe_nonneg
      linarith only [hh])
  have hLiftErr (p : M) (s : Cell) (hs : Near p s) (x : E)
      (hx : x ∈ convexHull ℝ (points p s : Set E)) :
      ‖lift p s hs x - ((σ : ℝ) • (G p).inclusion x + e p)‖ ≤ (ε : ℝ) * (σ : ℝ) * 12 := by
    let A := centeredAffine ((σ : ℝ) • (G p).inclusion) 0 (e p)
    have hA (y : E) : A y = (σ : ℝ) • (G p).inclusion y + e p := by
      simp only [A, centeredAffine_apply, sub_zero, ContinuousLinearMap.smul_apply]
    rw [← hA]
    have hvA (i : Option (Fin n)) :
        ‖v (s i) - A (basis p s hs i)‖ ≤ (ε : ℝ) * (σ : ℝ) * 12 := by
      rw [hA]; exact hVertexErr p s hs i
    have hb : (basis p s hs : Option (Fin n) → E) = P p ∘ s := funext (hbasis p s hs)
    have hx' : x ∈ convexHull ℝ (range (basis p s hs)) := by
      rw [hb, ← image_univ, ← Finset.coe_univ, ← Finset.coe_image]
      exact hx
    change ‖interpolationAffine (basis p s hs) (fun i => v (s i)) x - A x‖ ≤ _
    rw [congrFun (interpolationAffine_eq _ _)]
    exact interpolation_compare_affine_on_convexHull _ _ A hvA hx'
  let g (p : M) (s : Cell) (hs : Near p s) : E → E := pr p ∘ e ∘ R ∘ lift p s hs
  have hgDeriv (p : M) (s : Cell) (hs : Near p s) (x : E)
      (hx : x ∈ convexHull ℝ (points p s : Set E)) :
      DifferentiableAt ℝ (g p s hs) x ∧
        ‖fderiv ℝ (g p s hs) x - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 := by
    have hdist := hNearHull p s hs (hliftHull p s hs hx).1
    have hbρ : lift p s hs x ∈ Metric.closedBall (e p) ρ :=
      Metric.mem_closedBall.mpr (by linarith only [hdist, hσ, hσρ])
    have hbδ : lift p s hs x ∈ Metric.closedBall (e p) δ :=
      Metric.mem_closedBall.mpr (by linarith only [hdist, hσ, hσδ])
    have hb : (basis p s hs : Option (Fin n) → E) = P p ∘ s := funext (hbasis p s hs)
    have hnorm (i : Option (Fin n)) : ‖basis p s hs i‖ ≤ 30 := by
      rw [hbasis p s hs]
      exact graphChart_coord_norm_le (G p) hσ (hSball p _ (hsmallS p (hs i)))
    have hdet : τ ≤ |(distanceGram (fun i j => dist (basis p s hs i) (basis p s hs j) ^ 2)).det| := by
      simp only [hbasis]
      exact hplain p s (fun i => hsmallS p (hs i))
    have hc := hcoord (basis p s hs) hnorm hdet
    have hi : (lift p s hs : E → F) = interpolation (basis p s hs) (fun i => v (s i)) :=
      interpolationAffine_eq _ _
    rw [hi] at hbρ
    have hd := hD p _ hbδ
    rw [hi] at hd
    obtain ⟨hg, hb⟩ := graphChart_cell_deriv_bound (G p) hσ (basis p s hs)
      (fun i => v (s i)) hc (hVertexErr p s hs) (by positivity) x hbρ hd
    have heq : g p s hs = fun y =>
        (σ : ℝ)⁻¹ • (G p).proj ((e ∘ R) (interpolation (basis p s hs) (fun i => v (s i)) y) - e p) := by
      funext y
      change pr p (e (R (lift p s hs y))) = _
      rw [hpr, congrFun hi]
      rfl
    rw [heq]
    exact ⟨hg, hb.trans hεDC⟩
  have hKU : MapsTo (id : F → F) K.space U := by
    intro z hz
    change z ∈ U
    obtain ⟨s, hs, hzs⟩ := hKspace ⟨z, hz⟩
    obtain ⟨-, p, hp, -⟩ := hs
    exact hball p (Metric.mem_closedBall.mpr (by
      linarith only [hNearHull p s hp hzs, hσδ, hσ]))
  let f : K.space → M := R ∘ Subtype.val
  have hfcont : Continuous f := hsmooth.continuousOn.comp_continuous continuous_subtype_val (fun z => hKU z.property)
  -- In projected coordinates the retraction is the identity plus a contraction.
  have hfiber (p : M) : ∃! q : K.space, f q = p := by
    let J := {s : Cell // Good s ∧ Near p s}
    let a (s : J) : K.faces := ⟨vertices s, hKcell s s.property.1⟩
    let B (s : J) := lift p s s.property.2
    let H (s : J) := g p s s.property.2
    have hj (s : J) : pr p '' convexHull ℝ ((a s).val : Set F) =
        convexHull ℝ (points p s : Set E) := hhull p s
    refine local_fiber_of_projected_pieces f p a (pr p) B ?_ ?_
      (r := 5) (by norm_num) ?_ ?_ (pr p ∘ e) (hprZero p) ?_ H (k := 1 / 2) (by norm_num) ?_ ?_ ?_
    · intro s x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact hliftVertex p s s.property.2 i
    · intro s t
      rw [hj s, hj t]
      exact hinter p s t s.property.1 t.property.1 s.property.2 t.property.2
    · intro x hx
      obtain ⟨s, hs, hsp, hx'⟩ := hcoverCells p x hx
      refine mem_iUnion.mpr ⟨⟨s, hs, hsp⟩, ?_⟩
      rwa [hj]
    · intro q hq
      obtain ⟨s, hs, hqs⟩ := hKspace q
      have hh := hpre p s hs hqs hq
      exact ⟨⟨s, hs, hh.1⟩, hqs, hh.2⟩
    · rintro q - ⟨s, hs⟩ hq
      have hd := hNearHull p s s.property.2 hs
      have hn := hnear q.val p
      have hm : e (R q.val) ∈ Metric.closedBall (e p) ρ :=
        Metric.mem_closedBall.mpr (by linarith only [hd, hn, hσ, hσρ])
      have hz : (G p).proj (e (R q.val) - e p) = 0 := by
        change (σ : ℝ)⁻¹ • (G p).proj (e (R q.val) - e p) = 0 at hq
        have heq := congrArg (fun x : E => (σ : ℝ) • x) hq
        simpa only [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul, smul_zero] using heq
      have heq := (G p).points _ hm (mem_range_self (R q.val))
      rw [hz, (G p).graph_zero] at heq
      exact hE.injective heq.symm
    · intro s q hq
      have heq := hliftLeft p s s.property.2 (convexHull_subset_affineSpan _ hq)
      change lift p s s.property.2 (pr p q.val) = q.val at heq
      change pr p (e (R q.val)) = pr p (e (R (lift p s s.property.2 (pr p q.val))))
      rw [heq]
    · intro s hz
      rw [hj s] at hz
      have heq := hLiftErr p s s.property.2 0 hz
      simp only [map_zero, smul_zero, zero_add] at heq
      have hn := hnear (B s 0) p
      have hh := graphChart_scaled_projection_lipschitz (G p) hσ (e p) (e (R (B s 0)))
      change dist (pr p (e p)) (H s 0) ≤ dist (e p) (e (R (B s 0))) / (σ : ℝ) at hh
      rw [hprZero, dist_comm (e p)] at hh
      apply hh.trans
      rw [div_le_iff₀ hσ]
      norm_num
      change dist (B s 0) (e p) ≤ _ at heq
      have he := mul_le_mul_of_nonneg_right hεle (show 0 ≤ (σ : ℝ) * 12 by positivity)
      linarith only [hn, heq, he, hσ]
    · intro s x hx
      exact hgDeriv p s s.property.2 x ((hj s) ▸ hx.1)
  have hfBij : Function.Bijective f := by
    constructor
    · intro x y hxy
      obtain ⟨q, -, hq⟩ := hfiber (f y)
      exact (hq x hxy).trans (hq y rfl).symm
    · intro p
      obtain ⟨q, hq, -⟩ := hfiber p
      exact ⟨q, hq⟩
  obtain ⟨Fhomeo, hFhomeo⟩ := homeomorph_of_finite_complex K hKfinite f hfcont hfBij
  refine ⟨d, K, hKfinite, Fhomeo, ?_⟩
  apply immersiveSimplexCharts_of_projected_deriv he hU hsmooth Fhomeo (AffineMap.id ℝ F) hKU
    (fun z => congrFun hFhomeo z)
  intro a ha z hz
  obtain ⟨-, s, hs, hsub⟩ := (hface a).mp ha
  let p := R z.val
  have hzs : z.val ∈ convexHull ℝ (vertices s : Set F) := convexHull_mono hsub hz
  have hp := (hpre p s hs hzs rfl).1
  let A : F →ᴬ[ℝ] E := ⟨pr p, (pr p).continuous_of_finiteDimensional⟩
  let B : E →ᴬ[ℝ] F := ⟨lift p s hp, (lift p s hp).continuous_of_finiteDimensional⟩
  have hAx : A z.val ∈ convexHull ℝ (points p s : Set E) := (hhull p s) ▸ mem_image_of_mem _ hzs
  have hBAx : B (A z.val) = z.val := hliftLeft p s hp (convexHull_subset_affineSpan _ hzs)
  have hg := (hgDeriv p s hp (A z.val) hAx).2
  have hgi := fderiv_injective_of_norm_sub_id_lt_one (g := g p s hp) (hg.trans_lt (by norm_num))
  have hRdiff' := ((hRet _ (hKU z.property)).contDiffAt (hU.mem_nhds (hKU z.property))).differentiableAt one_ne_zero
  have hADF : DifferentiableAt ℝ (A ∘ e ∘ R) z.val := A.differentiableAt.comp _ hRdiff'
  have hADF' : HasFDerivAt (A ∘ e ∘ R) (fderiv ℝ (A ∘ e ∘ R) z.val) (B (A z.val)) :=
    hBAx.symm ▸ hADF.hasFDerivAt
  have hchain := (hADF'.comp (A z.val) B.hasFDerivAt).fderiv
  change fderiv ℝ (g p s hp) (A z.val) =
    (fderiv ℝ (A ∘ e ∘ R) z.val).comp B.contLinear at hchain
  rw [hchain] at hgi
  -- The affine lift inverts the projection on the direction of each face.
  have hlin (w : (affineSpan ℝ (a : Set F)).direction) :
      B.contLinear (A.contLinear w.val) = w.val := by
    have hspan : z.val ∈ affineSpan ℝ (vertices s : Set F) := convexHull_subset_affineSpan _ hzs
    have hw : w.val ∈ (affineSpan ℝ (vertices s : Set F)).direction :=
      (AffineSubspace.direction_le (affineSpan_mono ℝ (show (a : Set F) ⊆ vertices s from hsub))) w.property
    have hplus := AffineSubspace.vadd_mem_of_mem_direction hw hspan
    have hleft := hliftLeft p s hp hplus
    change B.toAffineMap (A.toAffineMap (w.val +ᵥ z.val)) = w.val +ᵥ z.val at hleft
    change ((B.toAffineMap.comp A.toAffineMap).linear) w.val = w.val
    rw [← vadd_vsub w.val z.val, AffineMap.linearMap_vsub]
    simp only [AffineMap.comp_apply]
    have hbase : B.toAffineMap (A.toAffineMap z.val) = z.val :=
      hliftLeft p s hp (convexHull_subset_affineSpan _ hzs)
    rw [hleft, hbase]
  refine ⟨A, fun u w h => ?_⟩
  apply Subtype.ext
  change fderiv ℝ (A ∘ e ∘ R) z.val u.val = fderiv ℝ (A ∘ e ∘ R) z.val w.val at h
  have hh := hgi (a₁ := A.contLinear u.val) (a₂ := A.contLinear w.val) (by
    simp only [ContinuousLinearMap.comp_apply, hlin]
    exact h)
  rw [← hlin u, ← hlin w, hh]


private theorem smoothTriangulation {n : ℕ} (M : Type*) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [CompactSpace M] :
    ∃ (m : ℕ) (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))),
      K.faces.Finite ∧
      ∃ f : K.space ≃ₜ M, SmoothSimplexCharts (n := n) K f := by
  cases n with
  | zero => exact smoothTriangulation_zero M
  | succ n =>
    rcases isEmpty_or_nonempty M with hM | hM
    · letI := hM
      letI : DiscreteTopology M := discreteTopology_iff_isOpen_singleton.mpr isEmptyElim
      exact smoothTriangulation_discrete M
    · letI := hM
      obtain ⟨m, K, hK, f, hf⟩ := smoothTriangulation_pos (Nat.zero_lt_succ n) M
      exact ⟨m, K, hK, f, smoothSimplexCharts_of_immersiveSimplexCharts hf⟩

private theorem normalize_smoothTriangulation {n : ℕ} (M : Type*) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [CompactSpace M] :
    ∃ (m : ℕ) (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))),
      K.faces.Finite ∧
      (∀ s ∈ K.faces, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → dist a b = 1) ∧
      ∃ f : K.space ≃ₜ M, SmoothSimplexCharts (n := n) K f := by
  obtain ⟨d, K, hK, f, hf⟩ := smoothTriangulation (n := n) M
  obtain ⟨m, L, hL, hunit, g, hg⟩ := normalize_complex K hK
  refine ⟨m, L, hL, hunit, g.trans f, fun t ht p hp => ?_⟩
  obtain ⟨s, hs, A, B, hAB⟩ := hg t ht
  obtain ⟨hp', hAp, _⟩ := hAB p hp
  obtain ⟨F, G, hF, hG, hEq⟩ := hf s hs (g p) hp'
  let A' : EuclideanSpace ℝ (Fin m) →ᴬ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ⟨A, A.continuous_of_finiteDimensional⟩
  let B' : EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] EuclideanSpace ℝ (Fin m) :=
    ⟨B, B.continuous_of_finiteDimensional⟩
  refine ⟨F ∘ A, B ∘ G, ?_, B'.contDiff.contDiffAt.comp _ hG, ?_⟩
  · rw [hAp] at hF
    exact hF.comp _ A'.contDiff.contDiffAt
  · filter_upwards [g.continuous.continuousAt.eventually hEq] with q hq hqt
    obtain ⟨hqs, hqA, hqB⟩ := hAB q hqt
    obtain ⟨h₁, h₂⟩ := hq hqs
    change extChartAt (𝓡 n) (f (g p)) (f (g q)) = F (A q.val) ∧
      B (G (extChartAt (𝓡 n) (f (g p)) (f (g q)))) = q.val
    rw [← hqA, h₂]
    exact ⟨h₁, hqB⟩

section

variable {n m : ℕ} {M : Type*} [EMetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M]
    {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))} {f : K.space ≃ₜ M}

private theorem simplex_chord_bound (h : SmoothSimplexCharts (n := n) K f)
    {s : Finset (EuclideanSpace ℝ (Fin m))} (hs : s ∈ K.faces) :
    ∃ C : ℝ≥0, ∀ p q : K.space,
      p.val ∈ convexHull ℝ (s : Set _) → q.val ∈ convexHull ℝ (s : Set _) →
      edist (f p) (f q) ≤ (C : ℝ≥0∞) * edist p.val q.val ∧
      edist p.val q.val ≤ (C : ℝ≥0∞) * edist (f p) (f q) := by
  classical
  let A := convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin m)))
  let inc : A → K.space := inclusion (K.convexHull_subset_space hs)
  have hinc : Topology.IsEmbedding inc := .inclusion _
  let g := f ∘ inc
  have hg : Topology.IsEmbedding g := f.isEmbedding.comp hinc
  let B := range g
  let e : A ≃ₜ B := hg.toHomeomorph
  have hA : IsCompact A := s.finite_toSet.isCompact_convexHull ℝ
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  letI : PreconnectedSpace A :=
    isPreconnected_iff_preconnectedSpace.mp (convex_convexHull ℝ _).isPreconnected
  have hB : IsCompact B := isCompact_range hg.continuous
  have hconn : IsPreconnected B := isPreconnected_range hg.continuous
  letI : MetricSpace B := EMetricSpace.toMetricSpace (fun a b => by
    have hsubset := hconn.subset_isClopen
      ⟨Metric.isClosed_eball_top (x := (a : M)), Metric.isOpen_eball⟩
      ⟨a.val, a.property, Metric.mem_eball_self (by simp)⟩
    rw [edist_comm]
    exact ne_of_lt (show edist (b : M) (a : M) < ⊤ from hsubset b.property))
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  have hlocal (p : A) : ∃ C : ℝ≥0, ∃ U ∈ 𝓝 p,
      (∀ a ∈ U, ∀ b ∈ U,
        edist (e a) (e b) ≤ (C : ℝ≥0∞) * edist a b ∧
        edist a b ≤ (C : ℝ≥0∞) * edist (e a) (e b)) := by
    obtain ⟨F, G, hF, hG, hEq⟩ := h s hs (inc p) p.property
    let c := extChartAt (𝓡 n) (g p)
    obtain ⟨CF, UF, hUF, lF⟩ := hF.exists_lipschitzOnWith
    obtain ⟨CG, UG, hUG, lG⟩ := hG.exists_lipschitzOnWith
    obtain ⟨Cc, Uc, hUc, lc⟩ := extChartAt_lipschitz_nhds (n := n) (g p)
    obtain ⟨Cd, Ud, hUd, ld⟩ := extChartAt_symm_lipschitz_nhds (n := n) (g p)
    have hcoord : ContinuousAt (fun a : A => c (g a)) p :=
      (continuousAt_extChartAt (I := 𝓡 n) (g p)).comp hg.continuous.continuousAt
    have hlocal : ∀ᶠ a : A in 𝓝 p, a.val ∈ UF ∧ c (g a) ∈ UG ∧
        g a ∈ Uc ∧ c (g a) ∈ Ud ∧ g a ∈ c.source ∧
        c (g a) = F a.val ∧ G (c (g a)) = a.val := by
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hUF,
        hcoord.preimage_mem_nhds hUG, hg.continuous.continuousAt.preimage_mem_nhds hUc,
        hcoord.preimage_mem_nhds hUd,
        hg.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡 n) (g p)),
        hinc.continuous.continuousAt.eventually hEq] with a aF aG ac ad asrc ae
      exact ⟨aF, aG, ac, ad, asrc, ae a.property⟩
    refine ⟨max (Cd * CF) (CG * Cc), _, hlocal, ?_⟩
    intro a ha b hb
    rcases ha with ⟨haF, haG, hac, had, hasrc, hae, hae'⟩
    rcases hb with ⟨hbF, hbG, hbc, hbd, hbsrc, hbe, hbe'⟩
    change edist (g a) (g b) ≤ _ * edist a.val b.val ∧
      edist a.val b.val ≤ _ * edist (g a) (g b)
    constructor
    · calc
        edist (g a) (g b) = edist (c.symm (c (g a))) (c.symm (c (g b))) := by
          rw [c.left_inv hasrc, c.left_inv hbsrc]
        _ ≤ (Cd : ℝ≥0∞) * edist (c (g a)) (c (g b)) := ld had hbd
        _ ≤ (Cd : ℝ≥0∞) * ((CF : ℝ≥0∞) * edist a.val b.val) := by
          rw [hae, hbe]
          gcongr
          exact lF haF hbF
        _ ≤ _ := by rw [← mul_assoc, ← ENNReal.coe_mul]; gcongr; exact le_max_left _ _
    · calc
        edist a.val b.val = edist (G (c (g a))) (G (c (g b))) := by rw [hae', hbe']
        _ ≤ (CG : ℝ≥0∞) * edist (c (g a)) (c (g b)) := lG haG hbG
        _ ≤ (CG : ℝ≥0∞) * ((Cc : ℝ≥0∞) * edist (g a) (g b)) := by
          gcongr
          exact lc hac hbc
        _ ≤ _ := by rw [← mul_assoc, ← ENNReal.coe_mul]; gcongr; exact le_max_right _ _
  have he : LocallyLipschitz e := fun p => by
    obtain ⟨C, U, hU, hLip⟩ := hlocal p
    exact ⟨C, U, hU, fun a ha b hb => (hLip a ha b hb).1⟩
  have he' : LocallyLipschitz e.symm := fun p => by
    obtain ⟨C, U, hU, hLip⟩ := hlocal (e.symm p)
    refine ⟨C, e.symm ⁻¹' U, e.symm.continuous.continuousAt.preimage_mem_nhds hU, ?_⟩
    intro a ha b hb
    simpa only [Homeomorph.apply_symm_apply] using (hLip (e.symm a) ha (e.symm b) hb).2
  obtain ⟨C₁, hC₁⟩ := he.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_univ (X := A))
  obtain ⟨C₂, hC₂⟩ := he'.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_univ (X := B))
  have h1 := lipschitzOnWith_univ.mp hC₁
  have h2 := lipschitzOnWith_univ.mp hC₂
  refine ⟨max C₁ C₂, fun p q hp hq => ?_⟩
  let a : A := ⟨p.val, hp⟩
  let b : A := ⟨q.val, hq⟩
  have hp' : (e a).val = f p := rfl
  have hq' : (e b).val = f q := rfl
  have h1' := (h1.weaken (le_max_left C₁ C₂)) a b
  have h2' := (h2.weaken (le_max_right C₁ C₂)) (e a) (e b)
  rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at h2'
  exact ⟨h1', h2'⟩

private theorem uniform_simplex_chord_bound (hf : K.faces.Finite) (h : SmoothSimplexCharts (n := n) K f) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ s ∈ K.faces, ∀ p q : K.space,
      p.val ∈ convexHull ℝ (s : Set _) → q.val ∈ convexHull ℝ (s : Set _) →
      edist (f p) (f q) ≤ (C : ℝ≥0∞) * edist p.val q.val ∧
      edist p.val q.val ≤ (C : ℝ≥0∞) * edist (f p) (f q) := by
  classical
  letI : Fintype K.faces := hf.fintype
  have hface (s : K.faces) := simplex_chord_bound h s.property
  choose D hD using hface
  refine ⟨max 1 (Finset.univ.sup D), le_max_left _ _, ?_⟩
  intro s hs p q hp hq
  have hbound : D ⟨s, hs⟩ ≤ max 1 (Finset.univ.sup D) :=
    (Finset.le_sup (f := D) (Finset.mem_univ ⟨s, hs⟩)).trans (le_max_right _ _)
  obtain ⟨h1, h2⟩ := hD ⟨s, hs⟩ p q hp hq
  exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩

end

private theorem finChain_le_sum {α : Type*} (D : α → α → ℝ≥0∞)
    (hself : ∀ a, D a a = 0) (htri : ∀ a b c, D a c ≤ D a b + D b c)
    {k : ℕ} (p : Fin (k + 1) → α) :
    D (p 0) (p (Fin.last k)) ≤ ∑ i : Fin k, D (p i.castSucc) (p i.succ) := by
  induction k with
  | zero => simp [hself, show Fin.last 0 = 0 by rfl]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    refine (htri _ (p (Fin.last k).castSucc) _).trans (add_le_add ?_ ?_)
    · simpa only [Function.comp_apply, Fin.castSucc_zero, Fin.succ_castSucc] using ih (p ∘ Fin.castSucc)
    · simp

open OMA.S_mo_330051 (simplexPathEDist)

private theorem simplexPathEDist_le_length {n m : ℕ} {M : Type*} [EMetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M]
    (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))) (hf : K.faces.Finite)
    (f : M ≃ₜ K.space) (C : ℝ≥0)
    (h : ∀ s ∈ K.faces, ∀ x y : M,
      (f x).val ∈ convexHull ℝ (s : Set _) → (f y).val ∈ convexHull ℝ (s : Set _) →
      edist (f x).val (f y).val ≤ (C : ℝ≥0∞) * edist x y)
    (γ : ℝ → M) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc 0 1)) :
    simplexPathEDist K (f (γ 0)) (f (γ 1)) ≤ (C : ℝ≥0∞) * pathELength (𝓡 n) γ 0 1 := by
  letI : Finite K.faces := hf.to_subtype
  let S (s : K.faces) := (fun u => (f (γ u)).val) ⁻¹'
    convexHull ℝ (s.val : Set (EuclideanSpace ℝ (Fin m)))
  have hc (s : K.faces) : IsClosed (S s ∩ Icc 0 1) := by
    have hconv : IsClosed (convexHull ℝ (s.val : Set (EuclideanSpace ℝ (Fin m)))) :=
      (s.val.finite_toSet.isCompact_convexHull ℝ).isClosed
    have hcon : Continuous (fun u : Icc (0 : ℝ) 1 => (f (γ u)).val) :=
      continuousOn_iff_continuous_restrict.mp (continuous_subtype_val.comp_continuousOn
        (f.continuous.comp_continuousOn hγ.continuousOn))
    convert isClosed_Icc.isClosedMap_subtype_val _ (hconv.preimage hcon) using 1
    ext u
    simp [S, and_comm]
  have hcover : Icc (0 : ℝ) 1 ⊆ ⋃ s : K.faces, S s := by
    intro u _
    obtain ⟨s, hs, hu⟩ := SimplicialComplex.mem_space_iff.mp (f (γ u)).property
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, hu⟩
  obtain ⟨k, p, hp0, hp1, hmono, hp⟩ := closedCover_chain S hc hcover
  let points : Fin (k + 1) → K.space := fun i => f (γ (p i))
  have hstep (i : Fin k) : ∃ s ∈ K.faces,
      (points i.castSucc).val ∈ convexHull ℝ (s : Set _) ∧
      (points i.succ).val ∈ convexHull ℝ (s : Set _) := by
    obtain ⟨s, hs, ht⟩ := hp i
    exact ⟨s, s.2, hs, ht⟩
  have hpI (i : Fin (k + 1)) : p i ∈ Icc (0 : ℝ) 1 :=
    ⟨hp0 ▸ hmono (Fin.zero_le i), hp1 ▸ hmono (Fin.le_last i)⟩
  have hbound (i : Fin k) :
      edist (points i.castSucc).val (points i.succ).val ≤
        (C : ℝ≥0∞) * pathELength (𝓡 n) γ (p i.castSucc) (p i.succ) := by
    obtain ⟨s, hs, hleft, hright⟩ := hstep i
    apply (h s hs _ _ hleft hright).trans
    gcongr
    rw [IsRiemannianManifold.out (I := 𝓡 n)]
    exact riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc (hpI _).1 (hpI _).2))
      rfl rfl (hmono (Fin.castSucc_le_succ i))
  have htelescope : ∀ {k : ℕ} (q : Fin (k + 1) → ℝ), Monotone q →
      (∑ i : Fin k, pathELength (𝓡 n) γ (q i.castSucc) (q i.succ)) =
      pathELength (𝓡 n) γ (q 0) (q (Fin.last k)) := by
    intro k q hq
    induction k with
    | zero => simp [show Fin.last 0 = 0 by rfl]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.succ_castSucc, ← Function.comp_apply (f := q) (g := Fin.castSucc)]
      rw [ih (q ∘ Fin.castSucc) (hq.comp (fun _ _ hab => Fin.castSucc_le_castSucc_iff.mpr hab))]
      simp only [Function.comp_apply, Fin.castSucc_zero, Fin.succ_last]
      exact pathELength_add (hq (Fin.zero_le _)) (hq (Fin.le_last _))
  calc
    simplexPathEDist K (f (γ 0)) (f (γ 1))
        ≤ ∑ i : Fin k, edist (points i.castSucc).val (points i.succ).val := by
      unfold simplexPathEDist
      exact iInf_le_of_le k (iInf_le_of_le points
        (iInf_le_of_le (by simp [points, hp0]) (iInf_le_of_le (by simp [points, hp1])
          (iInf_le _ hstep))))
    _ ≤ ∑ i : Fin k, (C : ℝ≥0∞) * pathELength (𝓡 n) γ (p i.castSucc) (p i.succ) :=
      Finset.sum_le_sum (fun i _ => hbound i)
    _ = (C : ℝ≥0∞) * pathELength (𝓡 n) γ 0 1 := by
      rw [← Finset.mul_sum, htelescope p hmono, hp0, hp1]

private theorem edist_le_simplexPathEDist {m : ℕ} {M : Type*} [EMetricSpace M]
    (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))) (f : K.space ≃ₜ M)
    (C : ℝ≥0) (hC : 0 < C)
    (h : ∀ s ∈ K.faces, ∀ p q : K.space,
      p.val ∈ convexHull ℝ (s : Set _) → q.val ∈ convexHull ℝ (s : Set _) →
      edist (f p) (f q) ≤ (C : ℝ≥0∞) * edist p.val q.val)
    (x y : K.space) :
    edist (f x) (f y) ≤ (C : ℝ≥0∞) * simplexPathEDist K x y := by
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  simp only [simplexPathEDist, ENNReal.mul_iInf_of_ne hC0 ENNReal.coe_ne_top, le_iInf_iff]
  intro k p hx hy hp
  subst x y
  calc
    edist (f (p 0)) (f (p (Fin.last k)))
        ≤ ∑ i : Fin k, edist (f (p i.castSucc)) (f (p i.succ)) :=
      finChain_le_sum edist edist_self edist_triangle (f ∘ p)
    _ ≤ ∑ i : Fin k, (C : ℝ≥0∞) * edist (p i.castSucc).val (p i.succ).val := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨s, hs, ha, hb⟩ := hp i
      exact h s hs _ _ ha hb
    _ = _ := (Finset.mul_sum ..).symm

private theorem simplexPathEDist_le_edist {n m : ℕ} {M : Type*} [EMetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M]
    (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))) (hf : K.faces.Finite)
    (f : M ≃ₜ K.space) (C : ℝ≥0) (hC : 0 < C)
    (h : ∀ s ∈ K.faces, ∀ x y : M,
      (f x).val ∈ convexHull ℝ (s : Set _) → (f y).val ∈ convexHull ℝ (s : Set _) →
      edist (f x).val (f y).val ≤ (C : ℝ≥0∞) * edist x y)
    (x y : M) :
    simplexPathEDist K (f x) (f y) ≤ (C : ℝ≥0∞) * edist x y := by
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  have div_iff {a b : ℝ≥0∞} : a < b / (C : ℝ≥0∞) ↔ (C : ℝ≥0∞) * a < b := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hC0) (Or.inl ENNReal.coe_ne_top), mul_comm a]
  by_contra! hbad
  have hdist : riemannianEDist (𝓡 n) x y < simplexPathEDist K (f x) (f y) / C := by
    rw [← IsRiemannianManifold.out (I := 𝓡 n)]
    exact div_iff.mpr hbad
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hdist
  have hle := simplexPathEDist_le_length K hf f C h γ hγ
  rw [hγ0, hγ1] at hle
  exact (div_iff.mp hlen).not_ge hle

theorem OMA.solution : type_of% @OMA.S_mo_330051.main := by
  intro n M _ _ _ _ _ _ _
  obtain ⟨m, K, hfinite, hunit, f, hsmooth⟩ := normalize_smoothTriangulation (n := n) M
  obtain ⟨C, hC, hface⟩ := uniform_simplex_chord_bound hfinite hsmooth
  have hpos : 0 < C := zero_lt_one.trans_le hC
  refine ⟨m, K, hfinite, hunit, f.symm, C, hC, fun x y => ⟨?_, ?_⟩⟩
  · refine simplexPathEDist_le_edist (n := n) K hfinite f.symm C hpos (fun s hs a b ha hb => ?_) x y
    simpa only [Homeomorph.apply_symm_apply] using (hface s hs (f.symm a) (f.symm b) ha hb).2
  · simpa only [Homeomorph.apply_symm_apply] using edist_le_simplexPathEDist K f C hpos
      (fun s hs p q hp hq => (hface s hs p q hp hq).1) (f.symm x) (f.symm y)
