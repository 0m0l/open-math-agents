import OMAStatements.S_mo_141131
import Mathlib
-- Credit: @pankajarm
/-!
Ergodic invariant probability measures with cofinite stabilizers live on one orbit.
1. `G` is Polish, and stabilizers are closed (a zero-one law for the Baire property on the closure
   of the stabilizer), so `G ⧸ G_x` is Polish and the orbit map is Borel.
2. The invariant probability on `G ⧸ G_x` pushes forward to an invariant probability `m`
   carried by the orbit of `x`.
3. For a Borel set `A`, the minimal norm element of the closed convex hull of the translates of the
   indicator of `A` in `L²(ν)` is invariant, hence constant; so convex combinations of translates
   converge a.e. to a constant.
4. For a.e. `x` this convergence also holds `m`-a.e., so `m A = ν A` on a countable
   generating algebra, and `m = ν`.
-/
open MeasureTheory Filter Set Topology
open scoped ENNReal

lemma polish_of_lcsc (Y : Type*) [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [SecondCountableTopology Y] : PolishSpace Y := by
  let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  let i : Y → UniformSpace.Completion Y := fun y => (y : UniformSpace.Completion Y)
  have hi : IsEmbedding i := UniformSpace.Completion.isUniformEmbedding_coe Y |>.isEmbedding
  have hd : DenseRange i := UniformSpace.Completion.denseRange_coe
  have : SecondCountableTopology (UniformSpace.Completion Y) := by
    have : TopologicalSpace.SeparableSpace (UniformSpace.Completion Y) :=
      hd.separableSpace hi.continuous
    exact UniformSpace.secondCountable_of_separable _
  have ho : IsOpen (range i) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, rfl⟩
    obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
    rw [hi.isInducing.nhds_eq_comap, mem_comap] at hxK
    obtain ⟨V, hV, hVK⟩ := hxK
    obtain ⟨W, hWV, hWo, hxW⟩ := mem_nhds_iff.1 hV
    refine mem_of_superset (hWo.mem_nhds hxW) ?_
    have h1 : W ⊆ closure (W ∩ range i) := by
      have := hd.open_subset_closure_inter hWo
      exact this
    have h2 : W ∩ range i ⊆ i '' K := by
      rintro _ ⟨hw, y, rfl⟩
      exact ⟨y, hVK (hWV hw), rfl⟩
    have h3 : IsClosed (i '' K) := (hK.image hi.continuous).isClosed
    exact h1.trans ((closure_minimal h2 h3).trans (image_subset_range _ _))
  have := ho.polishSpace
  exact (hi.toHomeomorph.isClosedEmbedding).polishSpace

lemma zero_one_residual {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [BaireSpace K] {S D : Set K} (hS : BaireMeasurableSet S) (hD : Dense D)
    (hinv : ∀ d ∈ D, (fun k => k * d) ⁻¹' S = S) :
    (∀ᶠ k in residual K, k ∈ S) ∨ (∀ᶠ k in residual K, k ∉ S) := by
  obtain ⟨U, hUo, hU⟩ := hS.residualEq_isOpen
  obtain ⟨V, hVo, hV⟩ := hS.compl.residualEq_isOpen
  rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · right
    filter_upwards [hU.mem_iff] with k hk using fun h => (hk.1 h).elim
  rcases V.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · left
    filter_upwards [hV.mem_iff] with k hk using by_contra fun h => (hk.1 h).elim
  exfalso
  obtain ⟨d, hd1, hd2⟩ := hD.inter_open_nonempty ((fun d => v * d) ⁻¹' U)
    (hUo.preimage (continuous_const_mul v)) ⟨v⁻¹ * u, by simpa using hu⟩
  have hc : Tendsto (fun k : K => k * d) (residual K) (residual K) :=
    tendsto_residual_of_isOpenMap (continuous_mul_const d) (isOpenMap_mul_right d)
  have h1 : ∀ᶠ k in residual K, k * d ∈ S ↔ k * d ∈ U := hc.eventually hU.mem_iff
  have h2 : ∀ᶠ k in residual K, k ∉ (fun k => k * d) ⁻¹' U ∩ V := by
    filter_upwards [h1, hV.mem_iff] with k hk1 hk2 hk
    have h3 : k ∈ (fun k => k * d) ⁻¹' S := hk1.2 hk.1
    rw [hinv d hd2] at h3
    exact hk2.2 hk.2 h3
  obtain ⟨k, hk1, hk2⟩ := (dense_of_mem_residual h2).inter_open_nonempty _
    ((hUo.preimage (continuous_mul_const d)).inter hVo) ⟨v, hd1, hv⟩
  exact hk2 hk1

lemma isClosed_stabilizer_of_measurable {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [MulAction G X] (x : X)
    (hm : Measurable fun g : G => g • x) : IsClosed (MulAction.stabilizer G x : Set G) := by
  set H := MulAction.stabilizer G x with hH
  let K := H.topologicalClosure
  have hKc : IsClosed (K : Set G) := H.isClosed_topologicalClosure
  have : LocallyCompactSpace K := hKc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let D : Set K := {k | (k : G) ∈ H}
  have hD : Dense D := by
    rw [dense_iff_closure_eq, eq_univ_iff_forall]
    intro k
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have : (Subtype.val '' D : Set G) = H := by
      ext g
      constructor
      · rintro ⟨k, hk, rfl⟩; exact hk
      · intro hg; exact ⟨⟨g, H.le_topologicalClosure hg⟩, hg, rfl⟩
    rw [mem_preimage]
    erw [this]
    exact k.2
  have : Nonempty X := ⟨x⟩
  have hf : Measurable fun k : K => (k : G) • x := hm.comp measurable_subtype_coe
  obtain ⟨a, ha⟩ := Filter.exists_eventuallyEq_const_of_forall_separating
    (l := residual K) (f := fun k : K => (k : G) • x) MeasurableSet (fun U hU => by
      refine zero_one_residual (S := (fun k : K => (k : G) • x) ⁻¹' U)
        (hf hU).baireMeasurableSet hD ?_
      intro d hd
      ext k
      have : (d : G) • x = x := hd
      simp [mul_smul, this])
  have ha' : ∀ᶠ k : K in residual K, (k : G) • x = a := ha
  have hsub : (K : Set G) ⊆ H := by
    intro t ht
    let t' : K := ⟨t, ht⟩
    have hc : ∀ s : K, Tendsto (fun k : K => s * k) (residual K) (residual K) := fun s =>
      tendsto_residual_of_isOpenMap (continuous_const_mul s) (isOpenMap_mul_left s)
    obtain ⟨k₀, hk₀⟩ := (dense_of_mem_residual ha').nonempty
    have hk₀' : (k₀ : G) • x = a := hk₀
    have h1 : ∀ᶠ k : K in residual K, (k : G) ∈ H := by
      filter_upwards [(hc k₀).eventually ha'] with k hk
      have h3 : (k₀ : G) • (k : G) • x = (k₀ : G) • x := by
        rw [hk₀', ← hk, smul_smul]; rfl
      exact MulAction.injective (k₀ : G) h3
    have h2 := ((hc t').eventually h1).and h1
    obtain ⟨k, hk1, hk2⟩ := (dense_of_mem_residual h2).nonempty
    exact (H.mul_mem_cancel_right hk2).1 hk1
  have : (H : Set G) = K := Subset.antisymm H.le_topologicalClosure hsub
  rw [this]; exact hKc

lemma exists_orbit_measure {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X]
    [StandardBorelSpace X] [MulAction G X] (hX : ∀ g : G, Measurable fun x : X => g • x) (x : X)
    (hm : Measurable fun g : G => g • x)
    (ρ : @Measure (G ⧸ MulAction.stabilizer G x) (borel _))
    (h1 : @IsProbabilityMeasure _ (borel _) ρ)
    (h2 : @SMulInvariantMeasure G (G ⧸ MulAction.stabilizer G x) _ (borel _) ρ) :
    ∃ m : Measure X, IsProbabilityMeasure m ∧
      (∀ g : G, MeasurePreserving (fun x : X => g • x) m m) ∧
      ∀ᵐ y ∂m, y ∈ MulAction.orbit G x := by
  have hc : IsClosed (MulAction.stabilizer G x : Set G) := isClosed_stabilizer_of_measurable x hm
  have : PolishSpace G := polish_of_lcsc G
  let : MeasurableSpace (G ⧸ MulAction.stabilizer G x) := borel _
  have : BorelSpace (G ⧸ MulAction.stabilizer G x) := ⟨rfl⟩
  have : T3Space (G ⧸ MulAction.stabilizer G x) := inferInstance
  have : PolishSpace (G ⧸ MulAction.stabilizer G x) := polish_of_lcsc _
  let o : G ⧸ MulAction.stabilizer G x → X := MulAction.ofQuotientStabilizer G x
  have ho : Measurable o := by
    have hq : Measurable (QuotientGroup.mk : G → G ⧸ MulAction.stabilizer G x) :=
      QuotientGroup.continuous_mk.measurable
    refine (hq.measurable_comp_iff_of_surjective QuotientGroup.mk_surjective).1 ?_
    exact hm
  have hr : MeasurableSet (range o) := by
    rw [← image_univ]
    exact MeasurableSet.univ.image_of_measurable_injOn ho
      (MulAction.injective_ofQuotientStabilizer G x).injOn
  refine ⟨ρ.map o, Measure.isProbabilityMeasure_map ho.aemeasurable, fun g => ⟨hX g, ?_⟩, ?_⟩
  · have hg : Measurable fun q : G ⧸ MulAction.stabilizer G x => g • q :=
      (continuous_const_smul g).measurable
    rw [Measure.map_map (hX g) ho]
    have : (fun x : X => g • x) ∘ o = o ∘ fun q => g • q := by
      ext q; exact (MulAction.ofQuotientStabilizer_smul G x g q).symm
    rw [this, ← Measure.map_map ho hg]
    congr 1
    ext s hs
    rw [Measure.map_apply hg hs]
    exact h2.measure_preimage_smul g hs
  · have h3 : ∀ᵐ y ∂(ρ.map o), y ∈ range o :=
      (ae_map_iff ho.aemeasurable hr).2 (Eventually.of_forall fun q => mem_range_self q)
    filter_upwards [h3] with y hy
    obtain ⟨q, rfl⟩ := hy
    exact MulAction.ofQuotientStabilizer_mem_orbit G x q

/-- Convex combinations of translates of an indicator function. -/
def avgSet (G : Type*) {X : Type*} [Group G] [MulAction G X] (A : Set X) : Set (X → ℝ) :=
  convexHull ℝ (range fun g : G => fun x : X => A.indicator (fun _ => (1 : ℝ)) (g • x))

lemma avgSet_props {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    (hX : ∀ g : G, Measurable fun x : X => g • x) {A : Set X} (hA : MeasurableSet A)
    (m : Measure X) [IsProbabilityMeasure m]
    (hm : ∀ g : G, MeasurePreserving (fun x : X => g • x) m m)
    {φ : X → ℝ} (hφ : φ ∈ avgSet G A) :
    Measurable φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧ ∫ x, φ x ∂m = m.real A := by
  let T : Set (X → ℝ) := {φ | Measurable φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧ ∫ x, φ x ∂m = m.real A}
  have hint : ∀ φ ∈ T, Integrable φ m := fun φ h =>
    Integrable.of_bound h.1.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h.2.1 x).1]; exact (h.2.1 x).2)
  have hT : Convex ℝ T := by
    intro φ h1 ψ h2 a b ha hb hab
    refine ⟨(h1.1.const_smul a).add (h2.1.const_smul b), fun x => ?_, ?_⟩
    · exact convex_Icc (0 : ℝ) 1 (h1.2.1 x) (h2.2.1 x) ha hb hab
    · have : ∫ x, (a • φ + b • ψ) x ∂m = ∫ x, (a * φ x + b * ψ x) ∂m := rfl
      rw [this, integral_add ((hint φ h1).const_mul a) ((hint ψ h2).const_mul b),
        integral_const_mul, integral_const_mul, h1.2.2, h2.2.2, ← add_mul, hab, one_mul]
  refine convexHull_min ?_ hT hφ
  rintro _ ⟨g, rfl⟩
  have hi : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  refine ⟨hi.comp (hX g), fun x => ?_, ?_⟩
  · by_cases h : g • x ∈ A <;> simp [h]
  · let e : X ≃ᵐ X := ⟨MulAction.toPerm g, hX g, hX g⁻¹⟩
    have he : MeasurePreserving e m m := hm g
    refine (he.integral_comp' (A.indicator fun _ => (1 : ℝ))).trans ?_
    rw [integral_indicator hA]; simp

lemma measure_eq_of_tendsto {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    (hX : ∀ g : G, Measurable fun x : X => g • x) {A : Set X} (hA : MeasurableSet A)
    (m : Measure X) [IsProbabilityMeasure m]
    (hm : ∀ g : G, MeasurePreserving (fun x : X => g • x) m m)
    {φ : ℕ → X → ℝ} (hφ : ∀ n, φ n ∈ avgSet G A) {c : ℝ}
    (hc : ∀ᵐ x ∂m, Tendsto (fun n => φ n x) atTop (𝓝 c)) : m.real A = c := by
  have h1 : Tendsto (fun n => ∫ x, φ n x ∂m) atTop (𝓝 (∫ _, c ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (avgSet_props hX hA m hm (hφ n)).1.aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun x => ?_) hc
    have h := (avgSet_props hX hA m hm (hφ n)).2.1 x
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2
  simp only [fun n => (avgSet_props hX hA m hm (hφ n)).2.2] at h1
  simpa using tendsto_nhds_unique tendsto_const_nhds h1

lemma exists_avg_tendsto {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] [MeasurableConstSMul G X] [ErgodicSMul G X ν]
    {A : Set X} (hA : MeasurableSet A) :
    ∃ (φ : ℕ → X → ℝ) (c : ℝ), (∀ n, φ n ∈ avgSet G A) ∧
      ∀ᵐ x ∂ν, Tendsto (fun n => φ n x) atTop (𝓝 c) := by
  have hX : ∀ g : G, Measurable fun x : X => g • x := fun g => measurable_const_smul g
  have hm : ∀ g : G, MeasurePreserving (fun x : X => g • x) ν ν :=
    fun g => measurePreserving_smul g ν
  let S : Set (Lp ℝ 2 ν) := {w | ∃ φ ∈ avgSet G A, w =ᵐ[ν] φ}
  have hSc : Convex ℝ S := by
    rintro w₁ ⟨φ₁, h1, h1'⟩ w₂ ⟨φ₂, h2, h2'⟩ a b ha hb hab
    refine ⟨a • φ₁ + b • φ₂, convex_convexHull ℝ _ h1 h2 ha hb hab, ?_⟩
    filter_upwards [Lp.coeFn_add (a • w₁) (b • w₂), Lp.coeFn_smul a w₁, Lp.coeFn_smul b w₂,
      h1', h2'] with x e1 e2 e3 e4 e5
    rw [e1, Pi.add_apply, e2, e3, Pi.smul_apply, Pi.smul_apply, e4, e5]
    rfl
  have hSne : S.Nonempty := by
    let φ : X → ℝ := fun x => A.indicator (fun _ => (1 : ℝ)) ((1 : G) • x)
    have hφ : φ ∈ avgSet G A := subset_convexHull ℝ _ ⟨1, rfl⟩
    have hp := avgSet_props hX hA ν hm hφ
    have hL : MemLp φ 2 ν := MemLp.of_bound hp.1.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hp.2.1 x).1]; exact (hp.2.1 x).2)
    exact ⟨hL.toLp φ, φ, hφ, hL.coeFn_toLp⟩
  have hSinv : ∀ (g : G), ∀ w ∈ S, DomMulAct.mk g • w ∈ S := by
    rintro g w ⟨φ, h1, h1'⟩
    refine ⟨fun x => φ (g • x), ?_, ?_⟩
    · let L : (X → ℝ) →ₗ[ℝ] (X → ℝ) := LinearMap.funLeft ℝ ℝ (fun x : X => g • x)
      have h3 : L φ ∈ L '' avgSet G A := mem_image_of_mem _ h1
      unfold avgSet at h3
      rw [L.image_convexHull] at h3
      refine convexHull_mono ?_ h3
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨k * g, ?_⟩
      ext x
      simp [L, LinearMap.funLeft_apply, mul_smul]
    · refine (DomMulAct.smul_Lp_ae_eq (DomMulAct.mk g) w).trans ?_
      exact (hm g).quasiMeasurePreserving.ae_eq_comp h1'
  have hKc : Convex ℝ (closure S) := hSc.closure
  have hKinv : ∀ (g : G), ∀ w ∈ closure S, DomMulAct.mk g • w ∈ closure S := by
    intro g w hw
    have hcont : Continuous fun w : Lp ℝ 2 ν => DomMulAct.mk g • w :=
      (isometry_smul (Lp ℝ 2 ν) (DomMulAct.mk g)).continuous
    exact map_mem_closure hcont hw (fun w hw => hSinv g w hw)
  obtain ⟨v, hvK, hv⟩ := exists_norm_eq_iInf_of_complete_convex hSne.closure
    isClosed_closure.isComplete hKc (0 : Lp ℝ 2 ν)
  have hmin := (norm_eq_iInf_iff_real_inner_le_zero hKc hvK).1 hv
  have hfix : ∀ g : G, DomMulAct.mk g • v = v := by
    intro g
    have h1 := hmin _ (hKinv g v hvK)
    have h2 : ‖DomMulAct.mk g • v‖ = ‖v‖ := DomMulAct.norm_smul_Lp _ _
    set u := DomMulAct.mk g • v
    have h3 : ‖u - v‖ ^ 2 ≤ 0 := by
      have e1 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := norm_sub_sq_real u v
      have e2 : inner ℝ (0 - v) (u - v) = - inner ℝ u v + ‖v‖ ^ 2 := by
        rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq,
          real_inner_comm]; ring
      rw [e2] at h1
      rw [e1, h2]; linarith
    have h4 : ‖u - v‖ = 0 := by nlinarith [norm_nonneg (u - v), sq_nonneg ‖u - v‖]
    exact sub_eq_zero.1 (norm_eq_zero.1 h4)
  have hvm : Measurable (v : X → ℝ) := (Lp.stronglyMeasurable v).measurable
  obtain ⟨c, hc⟩ : ∃ c : ℝ, (v : X → ℝ) =ᵐ[ν] Function.const X c := by
    refine Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
    have h5 := aeconst_of_forall_preimage_smul_ae_eq G (μ := ν) (s := (v : X → ℝ) ⁻¹' U)
      (hvm hU).nullMeasurableSet (fun g => by
        have h6 := DomMulAct.smul_Lp_ae_eq (DomMulAct.mk g) v
        rw [hfix g] at h6
        refine eventuallyEq_set.2 ?_
        filter_upwards [h6] with x hx
        have hx' : (v : X → ℝ) x = (v : X → ℝ) (g • x) := hx
        simp only [mem_preimage, ← hx'])
    rcases eventuallyConst_set.1 h5 with h | h
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨w, hwS, hw⟩ := mem_closure_iff_seq_limit.1 hvK
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
  choose φ hφ hφ' using hwS
  refine ⟨fun n => φ (ns n), c, fun n => hφ _, ?_⟩
  filter_upwards [hns, hc, ae_all_iff.2 hφ'] with x h1 h2 h3
  have h2' : (v : X → ℝ) x = c := h2
  rw [h2'] at h1
  simpa only [h3] using h1

lemma orbit_conull {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [MulAction G X] [MeasurableSMul₂ G X]
    (m : Measure X) [IsProbabilityMeasure m]
    (hm : ∀ g : G, MeasurePreserving (fun x : X => g • x) m m)
    (x : X) (hx : ∀ᵐ y ∂m, y ∈ MulAction.orbit G x)
    (μ : Measure G) [SFinite μ] [NeZero μ] [μ.IsMulRightInvariant]
    {E : Set X} (hE : MeasurableSet E) (hxE : ∀ᵐ k ∂μ, k • x ∈ E) : ∀ᵐ y ∂m, y ∈ E := by
  have h1 : ∀ᵐ y ∂m, ∀ᵐ k ∂μ, k • y ∈ E := by
    filter_upwards [hx] with y hy
    obtain ⟨g, rfl⟩ := hy
    have := (measurePreserving_mul_right μ g).quasiMeasurePreserving.ae hxE
    filter_upwards [this] with k hk
    simpa [mul_smul] using hk
  have h2 : MeasurableSet {p : G × X | p.1 • p.2 ∈ E} := measurable_smul hE
  have h3 := (Measure.ae_ae_comm (μ := μ) (ν := m) (p := fun k y => k • y ∈ E) h2).2 h1
  obtain ⟨k, hk⟩ := h3.exists
  have h4 := (hm k⁻¹).quasiMeasurePreserving.ae hk
  filter_upwards [h4] with y hy
  simpa using hy

lemma ergodic_cofinite_orbit {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] [MulAction G X] [MeasurableSMul₂ G X]
    [ErgodicSMul G X ν]
    (hcof : ∀ᵐ x ∂ν, OMA.S_mo_141131.IsCofinite (MulAction.stabilizer G x)) :
    ∃ x : X, ∀ᵐ y ∂ν, y ∈ MulAction.orbit G x := by
  have hX : ∀ g : G, Measurable fun x : X => g • x := fun g => measurable_const_smul g
  have hν : ∀ g : G, MeasurePreserving (fun x : X => g • x) ν ν :=
    fun g => measurePreserving_smul g ν
  let μ : Measure G := (Measure.haar : Measure G).inv
  have hμ0 : NeZero μ := ⟨by
    intro h
    have h1 : μ univ = (Measure.haar : Measure G) univ := by
      simp [μ, Measure.inv_apply]
    rw [h] at h1
    exact NeZero.ne (Measure.haar : Measure G) (Measure.measure_univ_eq_zero.1 h1.symm)⟩
  let C : Set (Set X) := generateSetAlgebra (MeasurableSpace.countableGeneratingSet X)
  have hCc : C.Countable :=
    countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  have hCg : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C := by
    rw [generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  have hCm : ∀ A ∈ C, MeasurableSet A := fun A hA => by
    rw [hCg]; exact MeasurableSpace.measurableSet_generateFrom hA
  have hCpi : IsPiSystem C := fun s hs t ht _ =>
    isSetAlgebra_generateSetAlgebra.inter_mem hs ht
  have key : ∀ A ∈ C, ∃ E : Set X, MeasurableSet E ∧ (∀ᵐ x ∂ν, x ∈ E) ∧
      ∀ m : Measure X, IsProbabilityMeasure m →
        (∀ g : G, MeasurePreserving (fun x : X => g • x) m m) → (∀ᵐ x ∂m, x ∈ E) →
        m A = ν A := by
    intro A hA
    obtain ⟨φ, c, hφ, hc⟩ := exists_avg_tendsto (G := G) ν (hCm A hA)
    obtain ⟨E, hEν, hEm, hE⟩ := hc.exists_measurable_mem
    refine ⟨E, hEm, hEν, fun m hmp hm hmE => ?_⟩
    have h1 := measure_eq_of_tendsto hX (hCm A hA) ν hν hφ hc
    have h2 := measure_eq_of_tendsto hX (hCm A hA) m hm hφ (hmE.mono fun x hx => hE x hx)
    exact (measureReal_eq_measureReal_iff).1 (h2.trans h1.symm)
  choose! E hEm hEν hE using key
  have hgood : ∀ᵐ x ∂ν, ∀ A ∈ C, ∀ᵐ k ∂μ, k • x ∈ E A := by
    rw [ae_ball_iff hCc]
    intro A hA
    have h2 : MeasurableSet {p : G × X | p.1 • p.2 ∈ E A} := measurable_smul (hEm A hA)
    refine (Measure.ae_ae_comm (μ := μ) (ν := ν) (p := fun k y => k • y ∈ E A) h2).1 ?_
    exact Eventually.of_forall fun k => (hν k).quasiMeasurePreserving.ae (hEν A hA)
  obtain ⟨x, hx1, hx2⟩ := (hcof.and hgood).exists
  obtain ⟨ρ, hρ1, hρ2⟩ := hx1
  obtain ⟨m, hm1, hm2, hm3⟩ := exists_orbit_measure hX x (measurable_smul_const x) ρ hρ1 hρ2
  have hmν : m = ν := by
    refine ext_of_generate_finite C hCg hCpi (fun A hA => ?_) (by simp)
    exact hE A hA m hm1 hm2 (orbit_conull m hm2 x hm3 μ (hEm A hA) (hx2 A hA))
  exact ⟨x, hmν ▸ hm3⟩

theorem OMA.solution : type_of% @OMA.S_mo_141131.main := by
  intro G _ _ _ _ _ _ X _ _ ν _ _ _ _ hcof _
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  exact ergodic_cofinite_orbit ν hcof
