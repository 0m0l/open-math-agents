import OMAStatements.S_mo_473603

namespace MO473603

open MeasureTheory

theorem strict_radial {M : Type*} [MetricSpace M] (o : M) (g : ℝ → ℝ)
    (hg : ∀ a b, a ≠ b → |g a - g b| < |a - b|) :
    ∀ x y, x ≠ y → |g (dist x o) - g (dist y o)| < dist x y := by
  intro x y hxy
  by_cases h : dist x o = dist y o
  · rw [h, sub_self, abs_zero]
    exact dist_pos.mpr hxy
  · exact (hg _ _ h).trans_le (abs_dist_sub_le x y o)

theorem ae_translate {M : Type*} [MeasurableSpace M] (μ : Measure M) [SFinite μ]
    (r : M → ℝ) (hr : Measurable r) (S : Set ℝ)
    (hS : MeasurableSet S) (h : ∀ᵐ t ∂volume, t ∈ S) :
    ∀ᵐ t : ℝ ∂volume, ∀ᵐ x ∂μ, t + r x ∈ S := by
  have hm : MeasurableSet {z : M × ℝ | z.2 + r z.1 ∈ S} :=
    hS.preimage (measurable_snd.add (hr.comp measurable_fst))
  apply (Measure.ae_ae_comm hm).mp
  filter_upwards with x
  exact (measurePreserving_add_right volume (r x)).quasiMeasurePreserving.ae h

theorem exists_translate {M : Type*} [MeasurableSpace M] (μ ν : Measure M) [SFinite ν]
    (hμ : μ ≪ ν) (r : M → ℝ) (hr : Measurable r) (S : Set ℝ)
    (hS : MeasurableSet S) (h : ∀ᵐ t ∂volume, t ∈ S) :
    ∃ t : ℝ, ∀ᵐ x ∂μ, t + r x ∈ S := by
  obtain ⟨t, ht⟩ := (ae_translate ν r hr S hS h).exists
  exact ⟨t, hμ.ae_le ht⟩

end MO473603

namespace MO473603

open MeasureTheory Set
open scoped ENNReal

noncomputable def signOn (S : Set ℝ) : ℝ → ℝ := by
  classical
  exact S.piecewise (fun _ => 1) (fun _ => -1)

theorem scalar_of_split (S : Set ℝ) (hS : MeasurableSet S)
    (hs : ∀ a b : ℝ, a < b → volume (Ioc a b ∩ S) ≠ 0 ∧ volume (Ioc a b ∩ Sᶜ) ≠ 0) :
    ∃ f : ℝ → ℝ,
      (∀ a b, a ≠ b → |f a - f b| < |a - b|) ∧
      ∀ᵐ x ∂volume, ∃ d : ℝ, HasDerivAt f d x ∧ |d| = 1 := by
  classical
  let g := signOn S
  let f (x : ℝ) := ∫ t in (0 : ℝ)..x, g t
  have hm : Measurable g := measurable_const.piecewise hS measurable_const
  have hn (x : ℝ) : |g x| = 1 := by
    change |signOn S x| = 1
    by_cases hx : x ∈ S <;> simp [signOn, hx]
  have hg : LocallyIntegrable g volume :=
    (locallyIntegrable_const (1 : ℝ)).mono hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using (hn x).le)
  have hi (a b : ℝ) : IntervalIntegrable g volume a b := by
    exact intervalIntegrable_iff.mpr ((hg.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hforward (a b : ℝ) (hab : a < b) : |f b - f a| < b - a := by
    have hf : f b - f a = ∫ x in a..b, g x := by
      exact intervalIntegral.integral_interval_sub_left (hi 0 b) (hi 0 a)
    have h₁ : (∫ x in a..b, g x) < ∫ _ in a..b, (1 : ℝ) := by
      refine intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
        hab.le (hi a b) intervalIntegrable_const
        (Filter.Eventually.of_forall fun x => (abs_le.mp (hn x).le).2) ?_
      rw [Measure.restrict_apply (measurableSet_lt hm measurable_const)]
      exact mt (measure_mono_null (by
        intro x hx
        refine ⟨?_, hx.1⟩
        change signOn S x < 1
        have hxS : x ∉ S := hx.2
        simp [signOn, hxS])) (hs a b hab).2
    have h₂ : (∫ _ in a..b, (-1 : ℝ)) < ∫ x in a..b, g x := by
      refine intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
        hab.le intervalIntegrable_const (hi a b)
        (Filter.Eventually.of_forall fun x => (abs_le.mp (hn x).le).1) ?_
      rw [Measure.restrict_apply (measurableSet_lt measurable_const hm)]
      exact mt (measure_mono_null (by
        intro x hx
        refine ⟨?_, hx.1⟩
        change -1 < signOn S x
        simp [signOn, hx.2])) (hs a b hab).1
    rw [hf, abs_lt]
    simpa using And.intro h₂ h₁
  refine ⟨f, ?_, ?_⟩
  · intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · rw [abs_sub_comm (f a), abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr h.le)]
      exact hforward a b h
    · rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
      exact hforward b a h
  · filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg] with x hx
    exact ⟨g x, hx 0, hn x⟩

theorem compact_positive_nowhereDense {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ K ⊆ U, IsCompact K ∧ Disjoint K (range ((↑) : ℚ → ℝ)) ∧ 0 < volume K := by
  let Q : Set ℝ := range ((↑) : ℚ → ℝ)
  have hc : Q.Countable := countable_range _
  have hp : 0 < volume (U \ Q) := by
    rw [measure_sdiff_null (hc.measure_zero volume)]
    exact hU.measure_pos volume hne
  obtain ⟨K, hKU, hK, hpos⟩ :=
    (hU.measurableSet.diff hc.measurableSet).exists_lt_isCompact (μ := volume) hp
  exact ⟨K, hKU.trans sdiff_subset, hK, disjoint_left.mpr fun _ hx => (hKU hx).2, hpos⟩

theorem exists_split_set :
    ∃ S : Set ℝ, MeasurableSet S ∧
      ∀ a b : ℝ, a < b → volume (Ioc a b ∩ S) ≠ 0 ∧ volume (Ioc a b ∩ Sᶜ) ≠ 0 := by
  classical
  let Q : Set ℝ := range ((↑) : ℚ → ℝ)
  let R := {ab : ℚ × ℚ // ab.1 < ab.2}
  let _ : Nonempty R := ⟨⟨(0, 1), by norm_num⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat R
  let U (i : ℕ) : Set ℝ := Ioo ((e i).val.1 : ℝ) ((e i).val.2 : ℝ)
  have hopen (i : ℕ) : IsOpen (U i) := isOpen_Ioo
  have hne (i : ℕ) : (U i).Nonempty := nonempty_Ioo.mpr (by exact_mod_cast (e i).property)
  let C := {K : Set ℝ // IsCompact K ∧ Disjoint K Q}
  have hchoose (n : ℕ) (W : C) :
      ∃ K : C, K.val ⊆ U (n / 2) \ W.val ∧ 0 < volume K.val := by
    have hW : IsClosed W.val := W.property.1.isClosed
    obtain ⟨x, hx, hxQ⟩ := Rat.denseRange_cast.inter_open_nonempty _ (hopen (n / 2)) (hne (n / 2))
    have hxW : x ∉ W.val := fun h => (disjoint_left.mp W.property.2 h hxQ)
    obtain ⟨K, hK, hc, hd, hp⟩ :=
      compact_positive_nowhereDense ((hopen (n / 2)).sdiff hW) ⟨x, hx, hxW⟩
    exact ⟨⟨K, hc, hd⟩, hK, hp⟩
  choose pick hsub hpos using hchoose
  let W : ℕ → C := Nat.rec ⟨∅, isCompact_empty, empty_disjoint _⟩ fun n w =>
    ⟨w.val ∪ (pick n w).val, w.property.1.union (pick n w).property.1,
      disjoint_union_left.mpr ⟨w.property.2, (pick n w).property.2⟩⟩
  let K (i : ℕ) : Set ℝ := (pick i (W i)).val
  have hW (i : ℕ) : (W (i+1)).val = (W i).val ∪ K i := rfl
  have hmono : Monotone (fun i => (W i).val) :=
    monotone_nat_of_le_succ (fun i => (hW i).symm ▸ subset_union_left)
  have hK (i : ℕ) : K i ⊆ U (i / 2) \ (W i).val := hsub i (W i)
  have hd {i j : ℕ} (h : i < j) : Disjoint (K i) (K j) := by
    apply disjoint_left.mpr
    intro x hxi hxj
    have hmem : x ∈ (W (i+1)).val := by rw [hW]; exact Or.inr hxi
    exact (hK j hxj).2 (hmono h hmem)
  let S := ⋃ i : ℕ, K (2*i)
  refine ⟨S, MeasurableSet.iUnion (fun i => (pick (2*i) (W (2*i))).property.1.isClosed.measurableSet), ?_⟩
  intro a b hab
  obtain ⟨r, har, hrb⟩ := exists_rat_btwn hab
  obtain ⟨s, hrs, hsb⟩ := exists_rat_btwn hrb
  have hrs' : r < s := by exact_mod_cast hrs
  obtain ⟨i, hi⟩ := he ⟨(r,s), hrs'⟩
  have hui : U i ⊆ Ioc a b := by
    unfold U
    rw [hi]
    exact fun x hx => ⟨har.trans hx.1, hx.2.le.trans hsb.le⟩
  have hKi : K (2*i) ⊆ U i := by
    have hz := (hK (2*i)).trans sdiff_subset
    rwa [show 2*i/2 = i by omega] at hz
  have hKj : K (2*i+1) ⊆ U i := by
    have hz := (hK (2*i+1)).trans sdiff_subset
    rwa [show (2*i+1)/2 = i by omega] at hz
  constructor
  · exact ((hpos (2*i) (W (2*i))).trans_le
      (measure_mono (subset_inter (hKi.trans hui) (subset_iUnion (fun j => K (2*j)) i)))).ne'
  · have hcompl : K (2*i+1) ⊆ Sᶜ := by
      intro x hx hxS
      obtain ⟨j, hj⟩ := mem_iUnion.mp hxS
      rcases lt_or_gt_of_ne (show 2*i+1 ≠ 2*j by omega) with h | h
      · exact disjoint_left.mp (hd h) hx hj
      · exact disjoint_left.mp (hd h) hj hx
    exact ((hpos (2*i+1) (W (2*i+1))).trans_le
      (measure_mono (subset_inter (hKj.trans hui) hcompl))).ne'

theorem exists_scalar :
    ∃ f : ℝ → ℝ,
      (∀ a b, a ≠ b → |f a - f b| < |a - b|) ∧
      ∀ᵐ x ∂volume, ∃ d : ℝ, HasDerivAt f d x ∧ |d| = 1 := by
  obtain ⟨S, hm, hs⟩ := exists_split_set
  exact scalar_of_split S hm hs

theorem exists_shifted_scalar {M : Type*} [MeasurableSpace M] (μ ν : Measure M)
    [SFinite ν] (hμ : μ ≪ ν) (r : M → ℝ) (hr : Measurable r) :
    ∃ (f : ℝ → ℝ) (t : ℝ),
      (∀ a b, a ≠ b → |f a - f b| < |a - b|) ∧
      ∀ᵐ x ∂μ, ∃ d : ℝ, HasDerivAt f d (t + r x) ∧ |d| = 1 := by
  obtain ⟨f, hstrict, hderiv⟩ := exists_scalar
  let G : Set ℝ := {x | ∃ d : ℝ, HasDerivAt f d x ∧ |d| = 1}
  have hnull : volume Gᶜ = 0 := ae_iff.mp hderiv
  obtain ⟨N, hN, hm, hz⟩ := exists_measurable_superset_of_null hnull
  have hgood : ∀ᵐ t ∂volume, t ∈ Nᶜ := ae_iff.mpr (by simpa using hz)
  obtain ⟨t, ht⟩ := exists_translate μ ν hμ r hr Nᶜ hm.compl hgood
  refine ⟨f, t, hstrict, ?_⟩
  filter_upwards [ht] with x hx
  by_contra hn
  exact hx (hN hn)

end MO473603

namespace MO473603

open Bundle Manifold MeasureTheory
open scoped ContDiff

theorem exists_contraction_of_radial {n : ℕ} {M : Type*} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] (μ ν : Measure M) [SFinite ν]
    (hμ : μ ≪ ν) (o : M)
    (hradial : ∀ᵐ x ∂μ,
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) (dist · o) x ∧
      ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) (dist · o) x‖ = 1) :
    ∃ f : M → ℝ, LipschitzWith 1 f ∧
      (∀ x y, x ≠ y → |f x - f y| < dist x y) ∧
      ∀ᵐ x ∂μ, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) f x ∧
        ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) f x‖ = 1 := by
  obtain ⟨f, t, hs, hd⟩ := exists_shifted_scalar μ ν hμ (dist · o) (measurable_id.dist measurable_const)
  let g : ℝ → ℝ := fun u => f (t + u)
  have hg : ∀ a b, a ≠ b → |g a - g b| < |a - b| := by
    intro a b hab
    simpa [g] using hs (t + a) (t + b) (by simpa using hab)
  have hstrict := strict_radial o g hg
  refine ⟨g ∘ (dist · o), lipschitzWith_iff_dist_le_mul.mpr ?_, hstrict, ?_⟩
  · intro x y
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · simpa [Real.dist_eq, Function.comp_def] using (hstrict x y hxy).le
  filter_upwards [hd, hradial] with x ⟨d, hdx, hnorm⟩ ⟨hr, hrnorm⟩
  have hg' : HasDerivAt g d (dist x o) := by
    simpa [g, Function.comp_def] using hdx.comp (dist x o) ((hasDerivAt_id (dist x o)).const_add t)
  have hm := hg'.hasFDerivAt.hasMFDerivAt.comp x hr.hasMFDerivAt
  refine ⟨hm.mdifferentiableAt, ?_⟩
  rw [hm.mfderiv]
  let A := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) (dist · o) x
  let B : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, ℝ) ((g ∘ (dist · o)) x) :=
    (ContinuousLinearMap.toSpanSingleton ℝ d).comp A
  change ‖B‖ = 1
  have hpoint (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) : ‖B v‖ = ‖A v‖ := by
    rw [norm_tangentSpace_vectorSpace, norm_tangentSpace_vectorSpace]
    change ‖(let a : ℝ := A v; a) * d‖ = ‖(let a : ℝ := A v; a)‖
    rw [norm_mul, Real.norm_eq_abs d, hnorm, mul_one]
  rw [← hrnorm]
  change ‖B‖ = ‖A‖
  exact le_antisymm
    (B.opNorm_le_bound (norm_nonneg A) fun v => (hpoint v).trans_le (A.le_opNorm v))
    (A.opNorm_le_bound (norm_nonneg B) fun v => (hpoint v).symm.trans_le (B.le_opNorm v))

end MO473603

namespace MO473603

open MeasureTheory Set OMA.S_mo_473603

theorem exists_sFinite_dominating {n : ℕ} {M : Type*} [MetricSpace M]
    [SecondCountableTopology M] [ChartedSpace (Model n) M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M)
    (hμ : HasVolumeNullSets (n := n) μ) :
    ∃ ν : Measure M, SFinite ν ∧ μ ≪ ν := by
  classical
  obtain ⟨s, hs, hcover⟩ := TopologicalSpace.countable_cover_nhds
    (fun x : M => chart_source_mem_nhds (Model n) x)
  let : Countable s := hs.to_subtype
  let c (i : s) := chartAt (Model n) (i : M)
  let g (i : s) : Model n → M := (c i).target.piecewise (c i).symm (fun _ => (i : M))
  have hg (i : s) : Measurable (g i) :=
    (c i).symm.continuousOn.measurable_piecewise continuous_const.continuousOn
      (c i).open_target.measurableSet
  let chartMeasure (i : s) : Measure M := ((volume : Measure (Model n)).restrict (c i).target).map (g i)
  have hc (i : s) : μ.restrict (c i).source ≪ chartMeasure i := by
    have hf : AEMeasurable (c i) (μ.restrict (c i).source) :=
      (c i).continuousOn.aemeasurable (c i).open_source.measurableSet
    have heq : ((μ.restrict (c i).source).map (c i)).map (g i) =
        μ.restrict (c i).source := by
      rw [AEMeasurable.map_map_of_aemeasurable (hg i).aemeasurable hf]
      refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
      filter_upwards [ae_restrict_mem (c i).open_source.measurableSet] with x hx
      simpa only [Function.comp_apply, id_eq, g, piecewise_eq_of_mem _ _ _ ((c i).mapsTo hx)] using
        (c i).left_inv hx
    rw [← heq]
    exact (hμ (i : M)).1.map (hg i)
  let ν := Measure.sum chartMeasure
  let (i : s) : SFinite (chartMeasure i) := inferInstanceAs (SFinite (((volume : Measure (Model n)).restrict _).map _))
  refine ⟨ν, inferInstanceAs (SFinite (Measure.sum chartMeasure)), Measure.AbsolutelyContinuous.mk ?_⟩
  intro t ht hz
  have hn (i : s) : μ (t ∩ (c i).source) = 0 := by
    rw [← Measure.restrict_apply ht]
    exact (Measure.absolutelyContinuous_sum_right i (hc i)) hz
  have hu : (⋃ i : s, (c i).source) = univ := by
    simpa [c, iUnion_subtype] using hcover
  have heq : t = ⋃ i : s, t ∩ (c i).source := by
    rw [← inter_iUnion, hu, inter_univ]
  rw [heq]
  exact measure_iUnion_null hn

open Bundle Manifold
open scoped ContDiff

theorem no_unit_differential_zero_dim {M : Type*} [MetricSpace M] [Nonempty M]
    [ChartedSpace (Model 0) M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model 0) x)]
    [MeasurableSpace M] (μ : Measure M) (hμ : HasVolumeNullSets (n := 0) μ)
    (f : M → ℝ) :
    ¬ (∀ᵐ x ∂μ, ‖mfderiv 𝓘(ℝ, Model 0) 𝓘(ℝ, ℝ) f x‖ = 1) := by
  intro h
  have hn : μ ≠ 0 := by
    intro hz
    let x : M := Classical.choice inferInstance
    let c := chartAt (Model 0) x
    have hpos : 0 < (volume : Measure (Model 0)) c.target :=
      c.open_target.measure_pos _ ⟨c x, c.mapsTo (mem_chart_source _ x)⟩
    have hnull : (volume.restrict c.target) univ = 0 :=
      (hμ x).2 (by simp [hz])
    rw [Measure.restrict_apply_univ] at hnull
    exact hpos.ne' hnull
  let : NeZero μ := ⟨hn⟩
  obtain ⟨x, hx⟩ := h.exists
  let : Subsingleton (TangentSpace 𝓘(ℝ, Model 0) x) :=
    inferInstanceAs (Subsingleton (Model 0))
  have hz : mfderiv 𝓘(ℝ, Model 0) 𝓘(ℝ, ℝ) f x = 0 := by
    ext v
    rw [Subsingleton.elim v 0]
    simp
  simp [hz] at hx

end MO473603

namespace MO473603

open Bundle Manifold Set
open scoped ContDiff ENNReal Topology

theorem exists_radial_descent {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
    (o x : M) {h ε : ℝ} (hh : 0 ≤ h) (hr : h ≤ dist x o) (hε : 0 < ε) :
    ∃ y : M, dist x y = h ∧ h - ε < dist x o - dist y o := by
  have hlt : riemannianEDist I x o < ENNReal.ofReal (dist x o + ε) := by
    rw [← IsRiemannianManifold.out (I := I), edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  obtain ⟨γ, h0, h1, hγ, hlength⟩ := exists_lt_of_riemannianEDist_lt hlt
  have hc : ContinuousOn (fun t => dist x (γ t)) (Icc 0 1) :=
    (continuous_const.dist continuous_id).comp_continuousOn hγ.continuousOn
  have hh' : h ∈ Icc (dist x (γ 0)) (dist x (γ 1)) := by
    simpa [h0, h1] using show h ∈ Icc 0 (dist x o) from ⟨hh, hr⟩
  obtain ⟨t, ht, hdist⟩ := intermediate_value_Icc zero_le_one hc hh'
  change dist x (γ t) = h at hdist
  refine ⟨γ t, hdist, ?_⟩
  have hleft := riemannianEDist_le_pathELength
    (I := I) (hγ.mono (Icc_subset_Icc_right ht.2)) h0 (rfl : γ t = γ t) ht.1
  have hright := riemannianEDist_le_pathELength
    (I := I) (hγ.mono (Icc_subset_Icc_left ht.1)) (rfl : γ t = γ t) h1 ht.2
  rw [← IsRiemannianManifold.out (I := I), edist_dist, hdist] at hleft
  rw [← IsRiemannianManifold.out (I := I), edist_dist] at hright
  have hsum : ENNReal.ofReal (h + dist (γ t) o) < ENNReal.ofReal (dist x o + ε) := by
    rw [ENNReal.ofReal_add hh dist_nonneg]
    exact (add_le_add hleft hright).trans_lt ((pathELength_add ht.1 ht.2).trans_lt hlength)
  have := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hsum
  linarith

theorem one_le_radial_local_bound {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
    {o x : M} (hxo : x ≠ o) {C : ℝ}
    (hC : ∀ᶠ y in 𝓝 x, dist x o - dist y o ≤ C * dist x y) :
    1 ≤ C := by
  by_contra! h
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hC
  let r := min (δ / 2) (dist x o)
  have hr : 0 < r := lt_min (by positivity) (dist_pos.mpr hxo)
  have hrδ : r < δ := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨y, hy, hdrop⟩ :=
    exists_radial_descent (I := I) o x hr.le (min_le_right _ _) (mul_pos (sub_pos.mpr h) hr)
  have hb : y ∈ Metric.ball x δ := by
    simpa [Metric.mem_ball, dist_comm y x, hy] using hrδ
  have hbound := hball hb
  change dist x o - dist y o ≤ C * dist x y at hbound
  rw [hy] at hbound
  nlinarith

end MO473603

namespace MO473603

open Bundle Filter Manifold Metric MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M]


theorem inverse_chart_lipschitz_ball (x : M) :
    ∃ (r : ℝ) (C : ℝ≥0), 0 < r ∧
      ball (extChartAt 𝓘(ℝ, E) x x) r ⊆ (extChartAt 𝓘(ℝ, E) x).target ∧
      LipschitzOnWith C (extChartAt 𝓘(ℝ, E) x).symm (ball (extChartAt 𝓘(ℝ, E) x x) r) := by
  let I := 𝓘(ℝ, E)
  let c := extChartAt I x
  obtain ⟨C, _, hC⟩ := eventually_enorm_mfderivWithin_symm_extChartAt_lt I x
  have ht := extChartAt_target_mem_nhdsWithin (I := I) x
  simp only [I, range_id, modelWithCornersSelf_coe, nhdsWithin_univ] at ht hC
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem ht hC)
  have htarget : ball (c x) r ⊆ c.target := fun _ hz => (hball hz).1
  refine ⟨r, C, hr, htarget, ?_⟩
  intro u hu v hv
  let η := ContinuousAffineMap.lineMap (R := ℝ) u v
  let γ := c.symm ∘ η
  have hη : Icc 0 1 ⊆ ⇑η ⁻¹' ball (c x) r := by
    rw [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap]
    exact (convex_ball _ _).segment_subset hu hv
  have hs : CMDiff[Icc 0 1] 1 η :=
    (contMDiff_iff_contDiff.mpr η.contDiff).contMDiffOn
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) :=
    (contMDiffOn_extChartAt_symm x).comp hs (hη.trans (preimage_mono htarget))
  have hlen : edist (c.symm u) (c.symm v) ≤ pathELength I γ 0 1 := by
    rw [IsRiemannianManifold.out (I := I)]
    exact riemannianEDist_le_pathELength hγ (by simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]) (by simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]) zero_le_one
  apply hlen.trans
  rw [← lintegral_fderiv_lineMap_eq_edist, pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc (fun t ht ↦ ?_)
  have heq : mfderiv[Icc 0 1] γ t =
      (mfderiv[range I] c.symm (η t)) ∘L (mfderiv[Icc 0 1] η t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (htarget (hη ht))
    · exact hs.mdifferentiableOn one_ne_zero t ht
    · exact (hη.trans (preimage_mono htarget)).trans (preimage_mono (extChartAt_target_subset_range x))
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have happly : mfderiv[Icc 0 1] γ t 1 =
      (mfderiv[range I] c.symm (η t)) (mfderiv[Icc 0 1] η t 1) := congr($heq 1)
  let : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) (η t)) :=
    normedAddCommGroupTangentSpaceVectorSpace (η t)
  let : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) (η t)) :=
    normedSpaceTangentSpaceVectorSpace (η t)
  rw [happly]
  apply (ContinuousLinearMap.le_opENorm
    (mfderiv[range I] c.symm (η t)) (mfderiv[Icc 0 1] η t 1)).trans
  gcongr
  · simpa only [I, modelWithCornersSelf_coe, range_id] using (hball (hη ht)).2.le
  · simp only [mfderivWithin_eq_fderivWithin]
    rfl

theorem ae_differentiable_in_inverse_chart [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
    (x : M) {f : M → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∃ r > 0, ball (extChartAt 𝓘(ℝ, E) x x) r ⊆ (extChartAt 𝓘(ℝ, E) x).target ∧
      ∀ᵐ u ∂ν.restrict (ball (extChartAt 𝓘(ℝ, E) x x) r),
        DifferentiableAt ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) u := by
  obtain ⟨r, C, hr, htarget, hLip⟩ := inverse_chart_lipschitz_ball (E := E) x
  have h := hf.comp_lipschitzOnWith hLip
  refine ⟨r, hr, htarget, ?_⟩
  filter_upwards [h.ae_differentiableWithinAt (μ := ν) measurableSet_ball,
    ae_restrict_mem measurableSet_ball] with u hu hb
  exact hu.differentiableAt (isOpen_ball.mem_nhds hb)

end MO473603

namespace MO473603

open Bundle Filter Manifold MeasureTheory Metric Set OMA.S_mo_473603
open scoped ContDiff Topology

theorem ae_mdifferentiable_of_lipschitz {n : ℕ} {M : Type*}
    [MetricSpace M] [SecondCountableTopology M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℝ, Model n) 1 M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
    [IsContinuousRiemannianBundle (Model n) (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Model n) M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) (hμ : HasVolumeNullSets (n := n) μ)
    {f : M → ℝ} {K : NNReal} (hf : LipschitzWith K f) :
    ∀ᵐ x ∂μ, MDifferentiableAt 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) f x := by
  classical
  let I := 𝓘(ℝ, Model n)
  have hlocal (x : M) : ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ᵐ y ∂μ.restrict U, MDifferentiableAt I 𝓘(ℝ, ℝ) f y := by
    let c := chartAt (Model n) x
    let e := extChartAt I x
    obtain ⟨r, hr, _, hdiff⟩ :=
      ae_differentiable_in_inverse_chart (volume : Measure (Model n)) x hf
    let B := ball (e x) r
    let U := c.source ∩ e ⁻¹' B
    have hU : IsOpen U := isOpen_extChartAt_preimage x isOpen_ball
    refine ⟨U, hU, ⟨mem_chart_source _ x, mem_ball_self hr⟩, ?_⟩
    have hchart : AEMeasurable c (μ.restrict c.source) :=
      c.continuousOn.aemeasurable c.open_source.measurableSet
    have hdiff' := (ae_restrict_iff' (s := B) measurableSet_ball).mp hdiff
    have htrans := (hμ x).1.ae_le
      (Filter.Eventually.filter_mono
        (ae_mono (Measure.restrict_le_self : volume.restrict c.target ≤ volume)) hdiff')
    have hpull := ae_of_ae_map hchart htrans
    filter_upwards [hpull.filter_mono (ae_mono (Measure.restrict_mono_set μ inter_subset_left)),
      ae_restrict_mem hU.measurableSet] with y hy hyU
    have hce : c y = e y := rfl
    have hd := hy (hce ▸ hyU.2)
    rw [hce] at hd
    have hcomp := hd.mdifferentiableAt.comp y (mdifferentiableAt_extChartAt (I := I) hyU.1)
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hyU.1] with z hz
    change f z = f (e.symm (e z))
    rw [e.left_inv (by simpa [e, extChartAt_source] using hz)]
  choose U hOpen hMem hDiff using hlocal
  obtain ⟨s, hs, hcover⟩ := TopologicalSpace.countable_cover_nhds
    (fun x => (hOpen x).mem_nhds (hMem x))
  have : Countable s := hs.to_subtype
  have hall (i : s) : ∀ᵐ y ∂μ, y ∈ U i → MDifferentiableAt I 𝓘(ℝ, ℝ) f y :=
    (ae_restrict_iff' (hOpen i).measurableSet).mp (hDiff i)
  filter_upwards [ae_all_iff.mpr hall] with y hy
  have hmem : y ∈ ⋃ x ∈ s, U x := by rw [hcover]; trivial
  simp only [mem_iUnion] at hmem
  obtain ⟨x, hx, hxy⟩ := hmem
  exact hy ⟨x, hx⟩ hxy

theorem volume_null_sets_singleton {n : ℕ} {M : Type*}
    [MetricSpace M] [ChartedSpace (Model n) M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) (hμ : HasVolumeNullSets (n := n) μ) (hn : 0 < n) (x : M) :
    μ {x} = 0 := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let c := chartAt (Model n) x
  have hc : AEMeasurable c (μ.restrict c.source) :=
    c.continuousOn.aemeasurable c.open_source.measurableSet
  have hz : (volume.restrict c.target) {c x} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton (c x))]
    exact measure_mono_null inter_subset_left (measure_singleton (c x))
  have hm : (μ.restrict c.source).map c {c x} = 0 := (hμ x).1 hz
  rw [Measure.map_apply_of_aemeasurable hc (measurableSet_singleton (c x)),
    Measure.restrict_apply' c.open_source.measurableSet] at hm
  apply measure_mono_null _ hm
  intro y hy
  rw [mem_singleton_iff.mp hy]
  exact ⟨rfl, mem_chart_source _ x⟩

end MO473603

namespace MO473603

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Topology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

/-- Express the coordinates in the tangent space at the chart center, with its Riemannian norm. -/
noncomputable def frozenChart (x : M) : M → TangentSpace 𝓘(ℝ, E) x :=
  (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ x ∘ extChartAt 𝓘(ℝ, E) x

theorem eventually_frozen_chart_derivative (x : M) {C : ℝ} (hC : 1 < C) :
    ∀ᶠ y in 𝓝 x,
      ‖((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ x).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) y)‖ < C := by
  let I := 𝓘(ℝ, E)
  filter_upwards [eventually_norm_symmL_trivializationAt_self_comp_lt E (TangentSpace I) x hC,
    chart_source_mem_nhds E x] with y hy hys
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hys]
  exact hy

theorem eventually_inverse_chart_derivative_frozen (x : M) {C : ℝ} (hC : 1 < C) :
    ∀ᶠ y in 𝓝 x,
      ‖(mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E)
          (extChartAt 𝓘(ℝ, E) x).symm (range (𝓘(ℝ, E))) (extChartAt 𝓘(ℝ, E) x y)).comp
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearMapAt ℝ x)‖ < C := by
  let I := 𝓘(ℝ, E)
  filter_upwards [eventually_norm_symmL_trivializationAt_comp_self_lt E (TangentSpace I) x hC,
    chart_source_mem_nhds E x] with y hy hys
  rw [← TangentBundle.symmL_trivializationAt (I := I) hys]
  have hleft := (extChartAt I x).left_inv (by simpa [extChartAt_source] using hys)
  convert! hy using 3 <;> congr

omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)] in
theorem frozen_chart_sub_le_path_length (x : M) (C : NNReal) {γ : ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1))
    (hsrc : ∀ t ∈ Icc 0 1, γ t ∈ (chartAt E x).source)
    (hbound : ∀ t ∈ Icc 0 1,
      ‖((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ x).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) (γ t))‖ ≤ C) :
    ‖frozenChart (E := E) x (γ 1) - frozenChart (E := E) x (γ 0)‖ₑ ≤
      C * pathELength 𝓘(ℝ, E) γ 0 1 := by
  let I := 𝓘(ℝ, E)
  let c := extChartAt I x
  let L := (trivializationAt E (TangentSpace I) x).symmL ℝ x
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (c ∘ γ) (Icc 0 1) :=
    contMDiffOn_extChartAt.comp hγ hsrc
  have hs : ContDiffOn ℝ 1 (L ∘ c ∘ γ) (Icc 0 1) :=
    L.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.mp hc)
  change ‖(L ∘ c ∘ γ) 1 - (L ∘ c ∘ γ) 0‖ₑ ≤ _
  refine (enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hs zero_le_one).trans ?_
  rw [pathELength_eq_lintegral_mfderivWithin_Icc, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have huniq := uniqueDiffOn_Icc zero_lt_one t ht
  have hd := (mdifferentiableAt_extChartAt (I := I) (hsrc t ht)).hasMFDerivAt
  have hj := (hγ.mdifferentiableOn one_ne_zero t ht).hasMFDerivWithinAt
  have hk := hd.comp_hasMFDerivWithinAt t hj
  have hF := L.hasFDerivAt.comp_hasFDerivWithinAt t hk.hasFDerivWithinAt
  rw [← fderivWithin_derivWithin, hF.fderivWithin huniq]
  change ‖(L.comp (mfderiv I 𝓘(ℝ, E) c (γ t))) (mfderiv[Icc 0 1] γ t 1)‖ₑ ≤ _
  refine (ContinuousLinearMap.le_opENorm
    (L.comp (mfderiv I 𝓘(ℝ, E) c (γ t))) _).trans ?_
  gcongr
  exact_mod_cast hbound t ht

theorem eventually_frozen_chart_sub_le_edist [IsRiemannianManifold 𝓘(ℝ, E) M]
    (x : M) {C : NNReal} (hC : 1 < (C : ℝ)) :
    ∀ᶠ y in 𝓝 x, ‖frozenChart (E := E) x y - frozenChart (E := E) x x‖ₑ ≤ C * edist x y := by
  let I := 𝓘(ℝ, E)
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show C ≠ 0 from (show 0 < C by exact_mod_cast (zero_lt_one.trans hC)).ne')
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (chart_source_mem_nhds E x) (eventually_frozen_chart_derivative (E := E) x hC))
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  rw [Metric.mem_ball, dist_comm] at hy
  by_contra! h
  let R := min (ENNReal.ofReal δ) (‖frozenChart (E := E) x y - frozenChart (E := E) x x‖ₑ / C)
  have hR : edist x y < R := by
    refine lt_min ?_ ((ENNReal.lt_div_iff_mul_lt (Or.inl hC0) (Or.inl ENNReal.coe_ne_top)).mpr ?_)
    · rw [edist_dist]
      exact ENNReal.ofReal_lt_ofReal_iff hδ |>.mpr hy
    · simpa [mul_comm] using h
  rw [IsRiemannianManifold.out (I := I)] at hR
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hR
  have hstay t (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ Metric.ball x δ := by
    have hfirst := riemannianEDist_le_pathELength (I := I)
      (hγ.mono (Icc_subset_Icc_right ht.2)) h0 (rfl : γ t = γ t) ht.1
    rw [← IsRiemannianManifold.out (I := I), edist_dist] at hfirst
    rw [Metric.mem_ball, dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp
      (hfirst.trans_lt ((pathELength_mono le_rfl ht.2).trans_lt
        (hlen.trans_le (min_le_left _ _))))
  have hdist := frozen_chart_sub_le_path_length x C hγ
    (fun t ht => (hball (hstay t ht)).1) (fun t ht => (hball (hstay t ht)).2.le)
  rw [h0, h1] at hdist
  have hshort := hlen.trans_le (min_le_right _ _)
  apply (not_lt_of_ge hdist)
  simpa [mul_comm] using (ENNReal.lt_div_iff_mul_lt (Or.inl hC0)
    (Or.inl ENNReal.coe_ne_top)).mp hshort

theorem eventually_edist_le_frozen_chart_sub [IsRiemannianManifold 𝓘(ℝ, E) M]
    (x : M) {C : NNReal} (hC : 1 < (C : ℝ)) :
    ∀ᶠ y in 𝓝 x, edist x y ≤ C *
      ‖frozenChart (E := E) x y - frozenChart (E := E) x x‖ₑ := by
  let I := 𝓘(ℝ, E)
  let c := extChartAt I x
  let T := trivializationAt E (TangentSpace I) x
  let L := T.symmL ℝ x
  let F := T.continuousLinearMapAt ℝ x
  have hc0 : c.symm (c x) = x := extChartAt_to_inv x
  have hc : ContinuousAt c.symm (c x) := continuousAt_extChartAt_symm x
  have ht := extChartAt_target_mem_nhdsWithin (I := I) x
  simp only [I, modelWithCornersSelf_coe, range_id, nhdsWithin_univ] at ht
  have hD : ∀ᶠ u in 𝓝 (c x), u ∈ c.target ∧
      ‖(mfderivWithin 𝓘(ℝ, E) I c.symm (range I) u).comp F‖ < (C : ℝ) := by
    have h := hc.eventually (show ∀ᶠ z in 𝓝 (c.symm (c x)), _ by
      rw [hc0]
      exact eventually_inverse_chart_derivative_frozen (E := E) x hC)
    filter_upwards [ht, h] with u hu hdu
    refine ⟨hu, ?_⟩
    have he := c.right_inv hu
    convert! hdu using 3 <;> congr <;> exact he.symm
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hD
  have hnear : ∀ᶠ y in 𝓝 x, c y ∈ Metric.ball (c x) r :=
    (continuousAt_extChartAt x).eventually (Metric.ball_mem_nhds _ hr)
  filter_upwards [hnear, extChartAt_source_mem_nhds (I := I) x] with y hy hys
  let η := ContinuousAffineMap.lineMap (R := ℝ) (c x) (c y)
  let γ := c.symm ∘ η
  have hη : Icc 0 1 ⊆ ⇑η ⁻¹' Metric.ball (c x) r := by
    rw [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap]
    exact (convex_ball _ _).segment_subset (Metric.mem_ball_self hr) hy
  have hηt : Icc 0 1 ⊆ ⇑η ⁻¹' c.target := fun _ h => (hball (hη h)).1
  have hs : CMDiff[Icc 0 1] 1 η :=
    (contMDiff_iff_contDiff.mpr η.contDiff).contMDiffOn
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) :=
    (contMDiffOn_extChartAt_symm x).comp hs hηt
  have hlen : edist x y ≤ pathELength I γ 0 1 := by
    rw [IsRiemannianManifold.out (I := I)]
    refine riemannianEDist_le_pathELength hγ ?_ ?_ zero_le_one
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq, hc0]
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq, c.left_inv hys]
  refine hlen.trans ?_
  rw [pathELength_eq_lintegral_mfderivWithin_Icc,
    ← show (∫⁻ _ in Icc (0 : ℝ) 1, (C : ℝ≥0∞) * ‖L (c y - c x)‖ₑ) =
      C * ‖frozenChart (E := E) x y - frozenChart (E := E) x x‖ₑ by
        change _ = C * ‖L (c y) - L (c x)‖ₑ
        rw [← map_sub]
        simp]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have heq : mfderiv[Icc 0 1] γ t =
      (mfderiv[range I] c.symm (η t)) ∘L (mfderiv[Icc 0 1] η t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (hηt ht)
    · exact hs.mdifferentiableOn one_ne_zero t ht
    · exact hηt.trans (preimage_mono (extChartAt_target_subset_range x))
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have hvel : mfderiv[Icc 0 1] η t 1 = c y - c x := by
    rw [mfderivWithin_eq_fderivWithin, fderivWithin_eq_fderiv
      (uniqueDiffOn_Icc zero_lt_one t ht) η.differentiableAt]
    rw [η.fderiv]
    simp [η, ContinuousAffineMap.lineMap, ContinuousAffineMap.contLinear, AffineMap.lineMap]
    exact one_smul ℝ _
  have hFL : F (L (c y - c x)) = c y - c x :=
    T.continuousLinearMapAt_symmL (R := ℝ) (FiberBundle.mem_baseSet_trivializationAt' x) _
  have happly : mfderiv[Icc 0 1] γ t 1 =
      ((mfderiv[range I] c.symm (η t)).comp F) (L (c y - c x)) := by
    have hcomp : mfderiv[Icc 0 1] γ t 1 =
        (mfderiv[range I] c.symm (η t)) (mfderiv[Icc 0 1] η t 1) := congr($heq 1)
    refine hcomp.trans ?_
    exact congrArg (fun w : E => (mfderiv[range I] c.symm (η t)) w) (hvel.trans hFL.symm)
  rw [happly]
  refine (ContinuousLinearMap.le_opENorm
    ((mfderiv[range I] c.symm (η t)).comp F) _).trans ?_
  gcongr
  exact_mod_cast (hball (hη ht)).2.le

end MO473603

namespace MO473603

open Bundle Filter Manifold Set
open scoped ContDiff ENNReal Topology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

theorem hasFDerivAt_in_frozen_chart {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) :
    HasFDerivAt
      (f ∘ (extChartAt 𝓘(ℝ, E) x).symm ∘
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearMapAt ℝ x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) (frozenChart (E := E) x x) := by
  let I := 𝓘(ℝ, E)
  let c := extChartAt I x
  let T := trivializationAt E (TangentSpace I) x
  let F := T.continuousLinearMapAt ℝ x
  let L := T.symmL ℝ x
  have hx : x ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hFL : F (L (c x)) = c x := T.continuousLinearMapAt_symmL hx _
  have hcx : c.symm (c x) = x := extChartAt_to_inv x
  have hc' : HasMFDerivAt 𝓘(ℝ, E) I c.symm (c x) L := by
    have hc := (mdifferentiableWithinAt_extChartAt_symm (mem_extChartAt_target (I := I) x)).hasMFDerivWithinAt
    rw [← TangentBundle.symmL_trivializationAt (I := I) (mem_chart_source E x)] at hc
    change HasMFDerivWithinAt 𝓘(ℝ, E) I c.symm (range I) (c x) L at hc
    have hRange : range I = univ := by simp [I]
    rw [hRange] at hc
    exact hasMFDerivWithinAt_univ.mp hc
  have houter := hf.hasMFDerivAt
  rw [← hcx] at houter
  have hcomp := (houter.comp (c x) hc').hasFDerivAt
  have hcomp' : HasFDerivAt (f ∘ c.symm)
      ((mfderiv I 𝓘(ℝ, ℝ) f x).comp L) (F (L (c x))) := by
    rw [hFL]
    convert! hcomp using 3 <;> congr <;> exact hcx.symm
  have h := hcomp'.comp (L (c x)) F.hasFDerivAt
  let D : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f x
  have heq : (D.comp L).comp F = D := by
    ext v
    exact congrArg D (T.symmL_continuousLinearMapAt hx v)
  change HasFDerivAt ((f ∘ c.symm) ∘ F) D (L (c x))
  change HasFDerivAt ((f ∘ c.symm) ∘ F) ((D.comp L).comp F) (L (c x)) at h
  rw [heq] at h
  exact h

theorem norm_mfderiv_dist_eq_one
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M]
    {o x : M} (hxo : x ≠ o)
    (hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (dist · o) x) :
    ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (dist · o) x‖ = 1 := by
  let I := 𝓘(ℝ, E)
  let c := extChartAt I x
  let T := trivializationAt E (TangentSpace I) x
  let F := T.continuousLinearMapAt ℝ x
  let L := T.symmL ℝ x
  let q := frozenChart (E := E) x
  let p := c.symm ∘ F
  let g : TangentSpace I x → ℝ := (dist · o) ∘ p
  let D := mfderiv I 𝓘(ℝ, ℝ) (dist · o) x
  have hD : HasFDerivAt g D (q x) := hasFDerivAt_in_frozen_chart hd
  have hx : x ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hpq {y : M} (hy : y ∈ c.source) : p (q y) = y := by
    change c.symm (F (L (c y))) = y
    rw [show F (L (c y)) = c y from T.continuousLinearMapAt_symmL hx _, c.left_inv hy]
  have hpx : p (q x) = x := hpq (mem_extChartAt_source x)
  have hc : ContinuousAt c.symm (c x) := continuousAt_extChartAt_symm x
  have hp : Tendsto p (𝓝 (q x)) (𝓝 x) := by
    have hF : F (q x) = c x := T.continuousLinearMapAt_symmL hx _
    have ht := hc.tendsto.comp (hF ▸ F.continuous.continuousAt.tendsto)
    simpa only [extChartAt_to_inv, p, c] using ht
  have hq : Tendsto q (𝓝 x) (𝓝 (q x)) :=
    L.continuous.continuousAt.tendsto.comp (continuousAt_extChartAt x).tendsto
  have hqp : ∀ᶠ u in 𝓝 (q x), q (p u) = u := by
    have hF : F (q x) = c x := T.continuousLinearMapAt_symmL hx _
    have ht := extChartAt_target_mem_nhdsWithin (I := I) x
    simp only [I, modelWithCornersSelf_coe, range_id, nhdsWithin_univ] at ht
    have hFt : Tendsto F (𝓝 (q x)) (𝓝 (c x)) := hF ▸ F.continuous.continuousAt.tendsto
    filter_upwards [hFt.eventually ht] with u hu
    change L (c (c.symm (F u))) = u
    rw [c.right_inv hu]
    exact T.symmL_continuousLinearMapAt hx u
  have hup : ‖D‖ ≤ 1 := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro a ha
    let C : NNReal := ⟨a, zero_le_one.trans ha.le⟩
    have hb := zero_le_one.trans ha.le
    refine D.opNorm_le_bound hb (fun v => ?_)
    rw [norm_tangentSpace_vectorSpace]
    let Dr : TangentSpace I x →L[ℝ] ℝ := D
    change ‖Dr v‖ ≤ _
    refine (Dr.le_opNorm v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    refine hD.le_of_lip' hb ?_
    filter_upwards [hp.eventually (eventually_edist_le_frozen_chart_sub (E := E) x (C := C) ha), hqp] with u hu huq
    have hr := ENNReal.toReal_mono (by finiteness) hu
    change (edist x (p u)).toReal ≤ ((C : ℝ≥0∞) * ‖q (p u) - q x‖ₑ).toReal at hr
    rw [huq] at hr
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_enorm, edist_dist,
      ENNReal.toReal_ofReal dist_nonneg] at hr
    have htri := abs_dist_sub_le (p u) x o
    rw [dist_comm (p u) x] at htri
    change ‖dist (p u) o - dist (p (q x)) o‖ ≤ _
    rw [hpx, Real.norm_eq_abs]
    exact htri.trans hr
  have hlo : 1 ≤ ‖D‖ := by
    by_contra! h
    let a := (‖D‖ + 1) / 2
    have ha : ‖D‖ < a := by dsimp [a]; linarith
    have ha1 : a < 1 := by dsimp [a]; linarith
    have ha0 : 0 ≤ a := (norm_nonneg D).trans ha.le
    let C : NNReal := ⟨2 / (1 + a), by positivity⟩
    have hC : 1 < (C : ℝ) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    have hCa : a * (C : ℝ) < 1 := by
      change a * (2 / (1 + a)) < 1
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      linarith
    have herr := (Asymptotics.isLittleO_iff.mp hD.isLittleO) (sub_pos.mpr ha)
    have hlocal : ∀ᶠ y in 𝓝 x, dist x o - dist y o ≤ (a * (C : ℝ)) * dist x y := by
      filter_upwards [hq.eventually herr, eventually_frozen_chart_sub_le_edist (E := E) x (C := C) hC,
        extChartAt_source_mem_nhds (I := I) x] with y he hm hy
      have hr := ENNReal.toReal_mono (by finiteness) hm
      simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_enorm, edist_dist,
        ENNReal.toReal_ofReal dist_nonneg] at hr
      let w : ℝ := D (q y - q x)
      have hlin := D.le_opNorm (q y - q x)
      rw [norm_tangentSpace_vectorSpace] at hlin
      change ‖w‖ ≤ ‖D‖ * ‖q y - q x‖ at hlin
      change ‖dist (p (q y)) o - dist (p (q x)) o - w‖ ≤
        (a - ‖D‖) * ‖q y - q x‖ at he
      rw [hpq hy, hpx] at he
      have hs := norm_sub_le (dist y o - dist x o - w) (-w)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at hs
      calc
        dist x o - dist y o ≤ ‖dist y o - dist x o‖ := by
          rw [Real.norm_eq_abs]; linarith [neg_abs_le (dist y o - dist x o)]
        _ ≤ a * ‖q y - q x‖ := by linarith
        _ ≤ (a * (C : ℝ)) * dist x y := by rw [mul_assoc]; gcongr
    exact hCa.not_ge (one_le_radial_local_bound (I := I) hxo hlocal)
  exact le_antisymm hup hlo

end MO473603

open Bundle Filter Manifold MeasureTheory MO473603 OMA.S_mo_473603
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_473603.main := by
  intro n M _ _ _ _ _ _ _ hmetric _ _ _ μ hμ
  constructor
  · intro hn
    let o : M := Classical.choice inferInstance
    obtain ⟨ν, hν, hdom⟩ := exists_sFinite_dominating μ hμ
    apply exists_contraction_of_radial μ ν hdom o
    have hcontinuous : IsContinuousRiemannianBundle (Model n)
        (fun x : M => TangentSpace 𝓘(ℝ, Model n) x) := by
      obtain ⟨G, hG, hEq⟩ := hmetric.exists_contMDiff
      exact ⟨⟨G, hG.continuous, hEq⟩⟩
    have hlip : LipschitzWith 1 (dist · o) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa [Real.dist_eq] using abs_dist_sub_le x y o
    have hdiff := ae_mdifferentiable_of_lipschitz μ hμ hlip
    have hne : ∀ᵐ x ∂μ, x ≠ o := ae_iff.mpr (by simpa using volume_null_sets_singleton μ hμ hn o)
    filter_upwards [hdiff, hne] with x hx hxo
    exact ⟨hx, norm_mfderiv_dist_eq_one hxo hx⟩
  · rintro ⟨f, _, _, hf⟩
    by_contra! h
    have hn : n = 0 := Nat.eq_zero_of_le_zero h
    subst n
    exact no_unit_differential_zero_dim μ hμ f (hf.mono fun _ hx => hx.2)
