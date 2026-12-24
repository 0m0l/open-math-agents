import OMAStatements.S_mo_450710

open OMA.S_mo_450710 Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology BigOperators NNReal Bundle

lemma omaFamily {W ι : Type*} [AddCommGroup W] [Module ℝ W] (p : SeminormFamily ℝ W ι) :
    letI : TopologicalSpace W := TopologicalSpace.generateFrom {U | ∃ (i : ι) (x : W) (r : ℝ), 0 < r ∧ U = (p i).ball x r}
    WithSeminorms p := by
  classical
  let t := p.moduleFilterBasis.topology
  have hp : @WithSeminorms ℝ W ι _ _ _ p t := ⟨rfl⟩
  let tg : TopologicalSpace W := TopologicalSpace.generateFrom {U | ∃ (i : ι) (x : W) (r : ℝ), 0 < r ∧ U = (p i).ball x r}
  change @WithSeminorms ℝ W ι _ _ _ p tg
  suffices tg = t by rw [this]; exact hp
  apply le_antisymm
  · change ∀ U, @IsOpen W t U → @IsOpen W tg U
    intro U hU
    have hc : ∀ x ∈ U, ∃ (s : Finset ι) (r : ℝ), 0 < r ∧ (s.sup p).ball x r ⊆ U := by
      let : TopologicalSpace W := t
      intro x hx
      obtain ⟨⟨s,r⟩, hr, hsub⟩ := hp.hasBasis_ball.mem_iff.mp (hU.mem_nhds hx)
      exact ⟨s,r,hr,hsub⟩
    rw [@isOpen_iff_mem_nhds W tg]
    intro x hx
    obtain ⟨s,r,hr,hsub⟩ := hc x hx
    apply Filter.mem_of_superset _ hsub
    have he : (s.sup p).ball x r = ⋂ i ∈ (s : Set ι), (p i).ball x r := by
      ext y
      simp only [Seminorm.mem_ball, mem_iInter, Finset.mem_coe]
      exact ⟨fun h i hi => lt_of_le_of_lt (Seminorm.le_finset_sup_apply hi) h,
        Seminorm.finset_sup_apply_lt hr⟩
    rw [he]
    let : TopologicalSpace W := tg
    have ho (i : ι) : @IsOpen W tg ((p i).ball x r) := by
      unfold tg
      apply TopologicalSpace.isOpen_generateFrom_of_mem
      exact ⟨i,x,r,hr,rfl⟩
    exact (isOpen_biInter_finset (fun i _ => ho i)).mem_nhds (by simp [Seminorm.mem_ball, hr])
  · change t ≤ TopologicalSpace.generateFrom _
    let : TopologicalSpace W := t
    apply TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr
    rintro U ⟨i,x,r,hr,rfl⟩
    have := hp.topologicalAddGroup
    exact isOpen_lt ((hp.continuous_seminorm i).comp (continuous_id.sub continuous_const)) continuous_const

noncomputable abbrev omaComp {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    (p : Seminorm ℝ W) (L : U →ₗ[ℝ] W) : Seminorm ℝ U := p.comp L

lemma omaSupComp {U W ι : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    (q : SeminormFamily ℝ W ι) (t : Finset ι) (L : U →ₗ[ℝ] W) :
    t.sup (fun i => omaComp (q i) L) = omaComp (t.sup q) L :=
  (SeminormFamily.finset_sup_comp (𝕜 := ℝ) q t L).symm

lemma omaBound {U W ι : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] {q : SeminormFamily ℝ W ι} (hq : WithSeminorms q) (L : U →ₗ[ℝ] W)
    (p : Seminorm ℝ U) (hp : @Continuous U ℝ (TopologicalSpace.induced L inferInstance) _ p) :
    ∃ (t : Finset ι) (c : ℝ≥0), ∀ x, p x ≤ (c : ℝ) * (t.sup q) (L x) := by
  let : TopologicalSpace U := TopologicalSpace.induced L inferInstance
  have h := LinearMap.withSeminorms_induced (𝕜 := ℝ) hq L
  obtain ⟨t,c,_,hle⟩ := Seminorm.bound_of_continuous h p hp
  rw [← SeminormFamily.finset_sup_comp] at hle
  exact ⟨t,c,fun x => hle x⟩

lemma omaAddInduced {U W ι : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] {q : SeminormFamily ℝ W ι} (hq : WithSeminorms q) (L : U →ₗ[ℝ] W) :
    @IsTopologicalAddGroup U (TopologicalSpace.induced L inferInstance) _ := by
  let : TopologicalSpace U := TopologicalSpace.induced L inferInstance
  exact (LinearMap.withSeminorms_induced (𝕜 := ℝ) hq L).topologicalAddGroup

lemma omaAffine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E × E → ℝ) (s t : Set E) (hs : IsOpen s) (ht : IsOpen t)
    (hf : ContDiffOn ℝ ∞ f (s ×ˢ t)) {a b : E} (ha : a ∈ s) (hb : b ∈ t) (j : ℕ) :
    ‖iteratedFDerivWithin ℝ j (fun y => f (a,y)) t b‖ ≤
    ‖iteratedFDerivWithin ℝ j f (s ×ˢ t) (a,b)‖ := by
  let L := ContinuousLinearMap.inr ℝ E E
  let g : E →ᴬ[ℝ] E × E := ContinuousAffineMap.const ℝ E (a,0) + L.toContinuousAffineMap
  have hg (y : E) : g y = (a,y) := by simp [g,L]
  have hL : g.contLinear = L := by simp [g]
  have he : g ⁻¹' (s ×ˢ t) = t := by ext y; simp [hg, ha]
  have hN : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  have hc := ((hf.of_le hN).ftaylorSeriesWithin ((hs.prod ht).uniqueDiffOn)).comp_continuousAffineMap g
  rw [he] at hc
  have heq : iteratedFDerivWithin ℝ j (f ∘ g) t b = (iteratedFDerivWithin ℝ j f (s ×ˢ t) (g b)).compContinuousLinearMap (fun _ => L) := by
    rw [← hL]
    exact (hc.eq_iteratedFDerivWithin_of_uniqueDiffOn (le_refl _) (ht.uniqueDiffOn) hb).symm
  have hfun : f ∘ g = fun y => f (a,y) := funext fun y => congrArg f (hg y)
  rw [← hfun, heq, hg]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hn : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp [L])
  simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg L) hn) (norm_nonneg (iteratedFDerivWithin ℝ j f (s ×ˢ t) (a,b)))

lemma omaSpanInt {V X : Type*} [AddCommGroup V] [Module ℝ V] [MeasurableSpace X]
    {T : Set V} {μ : Measure X} (B : Submodule.span ℝ T →ₗ[ℝ] (X → ℝ))
    (h : ∀ v (hv : v ∈ T), Integrable (B ⟨v,Submodule.subset_span hv⟩) μ) :
    ∀ v, Integrable (B v) μ := by
  rintro ⟨v,hv⟩
  induction hv using Submodule.span_induction with
  | mem v hv => exact h v hv
  | zero => change Integrable (B 0) μ; rw [map_zero]; exact integrable_zero X ℝ μ
  | add v w hv hw ihv ihw =>
    change Integrable (B ((⟨v,hv⟩ : Submodule.span ℝ T) + ⟨w,hw⟩)) μ
    rw [map_add]
    exact ihv.add ihw
  | smul r v hv ihv =>
    change Integrable (B (r • (⟨v,hv⟩ : Submodule.span ℝ T))) μ
    rw [map_smul]
    exact ihv.smul r

lemma omaShell {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] (R : CompactExhaustion X) :
    ∃ D : ℕ → Set X, (∀ i, MeasurableSet (D i)) ∧ (∀ i, D i ⊆ R i) ∧
       Pairwise (fun i j => Disjoint (D i) (D j)) ∧
       (∀ N, R N ⊆ ⋃ i ∈ Finset.range (N+1), D i) ∧
       (∀ i N, N < i → Disjoint (R N) (D i)) := by
  let D : ℕ → Set X := disjointed (fun i => R i)
  have hm : Monotone (fun i => R i) := fun _ _ h => R.subset h
  refine ⟨D, MeasurableSet.disjointed (fun j => (R.isCompact j).isClosed.measurableSet),
    fun i => disjointed_le _ _, disjoint_disjointed _, ?_, ?_⟩
  · intro N
    rw [show (⋃ i ∈ Finset.range (N+1), D i) = partialSups (fun i => R i) N from biUnion_range_succ_disjointed _ _]
    rw [hm.partialSups_eq]
  · intro i N hN
    rw [Set.disjoint_left]
    intro x hx hD
    change x ∈ disjointed (fun i => R i) i at hD
    rw [disjointed_apply] at hD
    exact hD.2 ((Finset.le_sup (f := fun i => R i) (Finset.mem_Iio.mpr hN)) hx)

lemma omaDom {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ]
    (R : CompactExhaustion X) (D : ℕ → Set X) (hD : ∀ i, MeasurableSet (D i))
    (hsub : ∀ i, D i ⊆ R i) (hDis : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hcov : ∀ N, R N ⊆ ⋃ i ∈ Finset.range (N+1), D i)
    (a : ℕ → ℝ) (f : X → ℝ) (K : Set X) (hK : IsCompact K) (hf : Integrable f μ)
    (hzero : ∀ x ∉ K, f x = 0) (ha : ∀ i, ∀ x ∈ D i, ‖f x‖ ≤ a i)
    (hza : ∀ i N, K ⊆ R N → N + 1 < i → a i = 0) :
    ‖∫ x, f x ∂μ‖ ≤ ∑' i, a i * μ.real (D i) := by
  obtain ⟨N,hN⟩ := R.exists_superset_of_isCompact hK
  rw [tsum_eq_sum (s := Finset.range ((N+1)+1)) (fun i hi => by rw [hza i N hN (by simpa using hi), zero_mul])]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ⋃ i ∈ Finset.range ((N+1)+1), D i)
    (fun x hx => hzero x (fun h => hx (hcov (N+1) (R.subset_succ N (hN h))))), integral_biUnion_finset _ (fun i _ => hD i)
    (fun i _ j _ hij => hDis hij) (fun _ _ => hf.integrableOn)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    norm_setIntegral_le_of_norm_le_const ((measure_mono (hsub i)).trans_lt (R.isCompact i).measure_lt_top) (ha i))

section
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X] [T2Space X]
  {I : ModelWithCorners ℝ E H}

def OmaGood (p : Seminorm ℝ (Test (X := X) I)) : Prop :=
  ∀ C : Set X, IsCompact C →
    @Continuous {f : Test (X := X) I // tsupport (f.val : X → ℝ) ⊆ C} ℝ
      (TopologicalSpace.induced (fun f => f.val.val) (smoothTopology (X := X) I))
      inferInstance (fun f => p f.val)

lemma omaTestFamily :
    letI : TopologicalSpace (Test (X := X) I) := testTopology (X := X) I
    WithSeminorms (fun p : {q : Seminorm ℝ (Test (X := X) I) // OmaGood q} => p.val) := by
  convert omaFamily (fun p : {q : Seminorm ℝ (Test (X := X) I) // OmaGood q} => p.val) using 1
  unfold testTopology
  congr 1
  ext U
  constructor
  · rintro ⟨p,c,r,hp,hr,rfl⟩
    exact ⟨⟨p,hp⟩,c,r,hr,rfl⟩
  · rintro ⟨p,c,r,hr,rfl⟩
    exact ⟨p.val,c,r,p.property,hr,rfl⟩

noncomputable def omaStage (C : Set X) : Submodule ℝ (Test (X := X) I) where
  carrier := {f | tsupport (f.val : X → ℝ) ⊆ C}
  zero_mem' := by change tsupport (0 : X → ℝ) ⊆ C; simp
  add_mem' := by
    intro f h hf hh
    change tsupport (fun x => f.val x + h.val x) ⊆ C
    exact (tsupport_add _ _).trans (union_subset hf hh)
  smul_mem' := by
    intro r f hf
    change tsupport (fun x => r • (f.val x)) ⊆ C
    exact (tsupport_smul_subset_right (fun _ => r) _).trans hf

noncomputable def omaStageMap (C : Set X) : omaStage (I := I) C →ₗ[ℝ] Smooth (X := X) I :=
  (testSubmodule I).subtype.comp (omaStage C).subtype

lemma omaGoodSum (p : ℕ → Seminorm ℝ (Test (X := X) I)) (hp : ∀ i, OmaGood (p i))
    (hl : ∀ C : Set X, IsCompact C → ∃ N, ∀ i ≥ N, ∀ f : omaStage (I := I) C, p i f.val = 0) :
    ∃ q : Seminorm ℝ (Test (X := X) I), OmaGood q ∧ ∀ f, q f = ∑' i, p i f := by
  classical
  have hz (f : Test (X := X) I) : Summable (fun i => p i f) := by
    obtain ⟨N,hN⟩ := hl _ f.property
    refine summable_of_ne_finset_zero (s := Finset.range N) ?_
    intro i hi
    exact hN i (Nat.le_of_not_gt (by simpa using hi)) ⟨f, Subset.rfl⟩
  let q : Seminorm ℝ (Test (X := X) I) := {
    toFun := fun f => ∑' i, p i f
    add_le' := by
      intro f g
      rw [← (hz f).tsum_add (hz g)]
      exact (hz (f+g)).tsum_le_tsum (fun i => map_add_le_add (p i) _ _) ((hz f).add (hz g))
    smul' := by intro c f; simp only [map_smul_eq_mul, tsum_mul_left]
    map_zero' := by simp
    neg' := fun f => by simp }
  refine ⟨q, ?_, fun _ => rfl⟩
  intro C hC
  obtain ⟨N,hN⟩ := hl C hC
  let : TopologicalSpace (omaStage (I := I) C) := TopologicalSpace.induced (fun f => f.val.val) (smoothTopology (X := X) I)
  change Continuous (fun f : omaStage (I := I) C => q f.val)
  have he (f : omaStage (I := I) C) : q f.val = ∑ i ∈ Finset.range N, p i f.val :=
    tsum_eq_sum (fun i hi => hN i (Nat.le_of_not_gt (by simpa using hi)) f)
  simp_rw [he]
  exact continuous_finsetSum _ (fun i _ => hp i C hC)

variable [IsManifold I ∞ X]

lemma omaCoord (f : Smooth (X := X) I) (x : X) :
    ContDiffOn ℝ ∞ (fun z => f ((extChartAt I x).symm z)) (extChartAt I x).target := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := I) (x := x))

noncomputable def omaSlice (x : X) : Test (X := X × X) (I.prod I) →ₗ[ℝ] Test (X := X) I where
  toFun F := ⟨⟨fun y => F.val (x,y), F.val.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)⟩, by
    apply (F.property.image continuous_snd).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (F.property.image continuous_snd).isClosed
    intro y hy
    exact ⟨(x,y), subset_tsupport _ hy, rfl⟩⟩
  map_add' F G := rfl
  map_smul' r F := rfl

lemma omaSlice_zero (F : Test (X := X × X) (I.prod I)) {x : X}
   (hx : x ∉ Prod.fst '' tsupport (F.val : X × X → ℝ)) : omaSlice x F = 0 := by
  apply Subtype.ext
  ext y
  exact not_ne_iff.mp (fun h => hx ⟨(x,y), subset_tsupport _ h, rfl⟩)

lemma omaSlice_support (F : Test (X := X × X) (I.prod I)) (x : X) :
  tsupport ((omaSlice x F).val : X → ℝ) ⊆ Prod.snd '' tsupport (F.val : X × X → ℝ) := by
  apply closure_minimal _ (F.property.image continuous_snd).isClosed
  intro y hy
  exact ⟨(x,y), subset_tsupport _ hy, rfl⟩

lemma omaCompCover (R : Set X) (hR : IsCompact R) :
    ∃ (s : Finset X) (D : X → Set E),
      (∀ a, IsCompact (D a)) ∧ (∀ a, D a ⊆ (extChartAt I a).target) ∧
      ∀ x ∈ R, ∃ a ∈ s, x ∈ (extChartAt I a).source ∧ extChartAt I a x ∈ D a := by
  let U := fun a : X => (extChartAt I a).source
  have hu (a : X) : IsOpen (U a) := isOpen_extChartAt_source _
  obtain ⟨s, hsub⟩ := hR.elim_finite_subcover U hu (fun x _ => mem_iUnion.mpr ⟨x, mem_extChartAt_source x⟩)
  obtain ⟨L, hL, hLu, hR'⟩ := hR.finite_compact_cover s U (fun a _ => hu a) hsub
  refine ⟨s, fun a => extChartAt I a '' L a,
    fun a => (hL a).image_of_continuousOn ((continuousOn_extChartAt a).mono (hLu a)),
    fun a => ((extChartAt I a).mapsTo.mono (hLu a) Subset.rfl).image_subset, ?_⟩
  intro x hx
  rw [hR'] at hx
  obtain ⟨a,ha⟩ := mem_iUnion.mp hx
  obtain ⟨has,hxL⟩ := mem_iUnion.mp ha
  exact ⟨a,has,hLu a hxL,mem_image_of_mem _ hxL⟩

variable [I.Boundaryless]

noncomputable def omaJet (x : X) (C : Set E) (hC : C ⊆ (extChartAt I x).target) (j : ℕ) :
    Smooth (X := X) I →ₗ[ℝ] C(C, E [×j]→L[ℝ] ℝ) where
  toFun f := ⟨fun z => iteratedFDerivWithin ℝ j (fun y => f ((extChartAt I x).symm y)) (extChartAt I x).target z,
    ((omaCoord f x).continuousOn_iteratedFDerivWithin (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)) (isOpen_extChartAt_target x).uniqueDiffOn).comp_continuous continuous_subtype_val (fun z => hC z.property)⟩
  map_add' f g := by
    ext z : 1
    change iteratedFDerivWithin ℝ j ((fun y => f ((extChartAt I x).symm y)) + (fun y => g ((extChartAt I x).symm y))) _ z.val = _
    rw [iteratedFDerivWithin_add_apply ((omaCoord f x).of_le (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)) _ (hC z.property))
      ((omaCoord g x).of_le (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)) _ (hC z.property)) (isOpen_extChartAt_target x).uniqueDiffOn (hC z.property)]
    rfl
  map_smul' r f := by
    ext z : 1
    change iteratedFDerivWithin ℝ j (r • (fun y => f ((extChartAt I x).symm y))) _ z.val = _
    rw [iteratedFDerivWithin_const_smul_apply ((omaCoord f x).of_le (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)) _ (hC z.property))
      (isOpen_extChartAt_target x).uniqueDiffOn (hC z.property)]
    rfl

structure OmaIndex where
  x : X
  C : Set E
  j : ℕ
  hc : IsCompact C
  ht : C ⊆ (extChartAt I x).target

noncomputable def omaP (a : OmaIndex (X := X) (I := I)) : Seminorm ℝ (Smooth (X := X) I) :=
  letI : CompactSpace a.C := isCompact_iff_compactSpace.mp a.hc
  (normSeminorm ℝ C(a.C, E [×a.j]→L[ℝ] ℝ)).comp (omaJet a.x a.C a.ht a.j)

lemma omaP_lt (a : OmaIndex (X := X) (I := I)) (f : Smooth (X := X) I) {ε : ℝ} (hε : 0 < ε) :
    omaP a f < ε ↔ ∀ y ∈ a.C, ‖iteratedFDerivWithin ℝ a.j (fun z => f ((extChartAt I a.x).symm z)) (extChartAt I a.x).target y‖ < ε := by
  let : CompactSpace a.C := isCompact_iff_compactSpace.mp a.hc
  change ‖omaJet a.x a.C a.ht a.j f‖ < ε ↔ _
  rw [ContinuousMap.norm_lt_iff _ hε]
  exact ⟨fun h y hy => h ⟨y, hy⟩, fun h y => h y y.property⟩

lemma omaSmoothFamily : @WithSeminorms ℝ (Smooth (X := X) I) _ _ _ _ omaP (smoothTopology (X := X) I) := by
  convert omaFamily (omaP (I := I) (X := X)) using 1
  unfold smoothTopology
  congr 1
  ext U
  constructor
  · rintro ⟨x,C,j,c,ε,hc,ht,hε,rfl⟩
    refine ⟨⟨x,C,j,hc,ht⟩,c,ε,hε,?_⟩
    ext f
    exact (omaP_lt ⟨x,C,j,hc,ht⟩ (f-c) hε).symm
  · rintro ⟨a,c,ε,hε,rfl⟩
    refine ⟨a.x,a.C,a.j,c,ε,a.hc,a.ht,hε,?_⟩
    ext f
    exact omaP_lt a (f-c) hε

lemma omaP_le (a : OmaIndex (X := X) (I := I)) (f : Smooth (X := X) I) {r : ℝ} (hr : 0 ≤ r) :
    omaP a f ≤ r ↔ ∀ y ∈ a.C, ‖iteratedFDerivWithin ℝ a.j (fun z => f ((extChartAt I a.x).symm z)) (extChartAt I a.x).target y‖ ≤ r := by
  let : CompactSpace a.C := isCompact_iff_compactSpace.mp a.hc
  change ‖omaJet a.x a.C a.ht a.j f‖ ≤ r ↔ _
  rw [ContinuousMap.norm_le _ hr]
  exact ⟨fun h y hy => h ⟨y, hy⟩, fun h y => h y y.property⟩

lemma omaSliceJet (F : Test (X := X × X) (I.prod I)) (a b x : X)
    (hx : x ∈ (extChartAt I a).source) {y : E} (hy : y ∈ (extChartAt I b).target) (j : ℕ) :
    ‖iteratedFDerivWithin ℝ j (fun z => (omaSlice x F).val ((extChartAt I b).symm z)) (extChartAt I b).target y‖ ≤
    ‖iteratedFDerivWithin ℝ j (fun z => F.val ((extChartAt (I.prod I) (a,b)).symm z))
      (extChartAt (I.prod I) (a,b)).target (extChartAt I a x,y)‖ := by
  have h := omaCoord F.val (a,b)
  rw [extChartAt_prod] at h ⊢
  have he : (fun z => (omaSlice x F).val ((extChartAt I b).symm z)) =
      (fun z => F.val (((extChartAt I a).prod (extChartAt I b)).symm (extChartAt I a x,z))) := by
    funext z
    change F.val (x,(extChartAt I b).symm z) =
      F.val ((extChartAt I a).symm (extChartAt I a x),(extChartAt I b).symm z)
    rw [(extChartAt I a).left_inv hx]
  rw [he]
  exact omaAffine _ _ _ (isOpen_extChartAt_target a) (isOpen_extChartAt_target b) h
    ((extChartAt I a).map_source hx) hy j

lemma omaJets (R : Set X) (hR : IsCompact R) (b : OmaIndex (X := X) (I := I)) :
    ∃ P : Seminorm ℝ (Smooth (X := X × X) (I.prod I)),
      @Continuous _ ℝ (smoothTopology (X := X × X) (I.prod I)) _ P ∧
      ∀ (F : Test (X := X × X) (I.prod I)) (x : X), x ∈ R → omaP b (omaSlice x F).val ≤ P F.val := by
  obtain ⟨s,D,hD,hDt,hcov⟩ := omaCompCover (I := I) R hR
  let a (i : X) : OmaIndex (X := X × X) (I := I.prod I) :=
    ⟨(i,b.x), D i ×ˢ b.C, b.j, (hD i).prod b.hc, by
      rw [extChartAt_prod]; exact Set.prod_mono (hDt i) b.ht⟩
  let : TopologicalSpace (Smooth (X := X × X) (I.prod I)) := smoothTopology (X := X × X) (I.prod I)
  let P := s.sup (fun i => omaP (a i))
  let ht := omaSmoothFamily (I := I.prod I) (X := X × X)
  let := ht.topologicalAddGroup
  refine ⟨P, Seminorm.continuous_finsetSup (fun i _ => ht.continuous_seminorm (a i)), ?_⟩
  intro F x hx
  obtain ⟨i,hi,hxs,hxD⟩ := hcov x hx
  apply (omaP_le b _ (apply_nonneg P F.val)).mpr
  intro y hy
  exact (omaSliceJet F i b.x x hxs (b.ht hy) b.j).trans
    (((omaP_le (a i) F.val (apply_nonneg _ _)).mp le_rfl _ ⟨hxD,hy⟩).trans
      (Seminorm.le_finset_sup_apply (p := fun k => omaP (a k)) hi))

lemma omaEval (R : Set X) (hR : IsCompact R) : ∃ P : Seminorm ℝ (Smooth (X := X) I),
    @Continuous _ ℝ (smoothTopology (X := X) I) _ P ∧ ∀ (f : Smooth (X := X) I) x, x ∈ R → ‖f x‖ ≤ P f := by
  obtain ⟨s,D,hD,hDt,hcov⟩ := omaCompCover (I := I) R hR
  let a (i : X) : OmaIndex (X := X) (I := I) := ⟨i,D i,0,hD i,hDt i⟩
  let : TopologicalSpace (Smooth (X := X) I) := smoothTopology (X := X) I
  let ht := omaSmoothFamily (I := I) (X := X)
  let := ht.topologicalAddGroup
  refine ⟨s.sup (fun i => omaP (a i)), Seminorm.continuous_finsetSup (fun i _ => ht.continuous_seminorm (a i)), ?_⟩
  intro f x hx
  obtain ⟨i,hi,hxs,hxD⟩ := hcov x hx
  have h := (omaP_le (a i) f (apply_nonneg _ _)).mp le_rfl _ hxD
  change ‖iteratedFDerivWithin ℝ 0 (fun z => f ((extChartAt I i).symm z)) _ (extChartAt I i x)‖ ≤ omaP (a i) f at h
  rw [norm_iteratedFDerivWithin_zero, (extChartAt I i).left_inv hxs] at h
  exact h.trans (Seminorm.le_finset_sup_apply (p := fun k => omaP (a k)) hi)

lemma omaStageAdd (C : Set X) :
    @IsTopologicalAddGroup (omaStage (I := I) C)
      (TopologicalSpace.induced (omaStageMap (I := I) C) (smoothTopology (X := X) I)) _ := by
  exact @omaAddInduced (omaStage (I := I) C) (Smooth (X := X) I) _ _ _ _ _
    (smoothTopology (X := X) I) _ (omaSmoothFamily (I := I) (X := X)) (omaStageMap C)

set_option maxHeartbeats 1500000 in
lemma omaLift (R : Set X) (hR : IsCompact R) (p : Seminorm ℝ (Test (X := X) I)) (hp : OmaGood p) :
    ∃ q : Seminorm ℝ (Test (X := X × X) (I.prod I)), OmaGood q ∧
      (∀ F x, x ∈ R → p (omaSlice x F) ≤ q F) ∧
      (∀ F, (∀ x ∈ R, omaSlice x F = 0) → q F = 0) := by
  classical
  let : TopologicalSpace (Smooth (X := X × X) (I.prod I)) := smoothTopology (X := X × X) (I.prod I)
  let ht := omaSmoothFamily (I := I.prod I) (X := X × X)
  let := ht.topologicalAddGroup
  have hBound (C : Set (X × X)) (hC : IsCompact C) : ∃ Q : Seminorm ℝ (Smooth (X := X × X) (I.prod I)), Continuous Q ∧
      ∀ (F : omaStage (I := I.prod I) C) (x : X), x ∈ R → p (omaSlice x F.val) ≤ Q F.val.val := by
    let D := Prod.snd '' C
    let L := omaStageMap (I := I) D
    let Q₀ : Seminorm ℝ (omaStage (I := I) D) := omaComp p (omaStage (I := I) D).subtype
    have hQ₀ : @Continuous (omaStage (I := I) D) ℝ (TopologicalSpace.induced L (smoothTopology (X := X) I)) _ Q₀ := hp D (hC.image continuous_snd)
    obtain ⟨t,c,hg⟩ := @omaBound (omaStage (I := I) D) (Smooth (X := X) I) _ _ _ _ _ (smoothTopology (X := X) I) _
      (omaSmoothFamily (I := I) (X := X)) L Q₀ hQ₀
    choose Q hQ hQB using omaJets (I := I) R hR
    refine ⟨c • t.sup Q, (Seminorm.continuous_finsetSup (fun i _ => hQ i)).const_smul c, ?_⟩
    intro F x hx
    have hsub : tsupport ((omaSlice x F.val).val : X → ℝ) ⊆ D :=
      (omaSlice_support F.val x).trans (Set.image_mono F.property)
    refine (hg ⟨omaSlice x F.val,hsub⟩).trans ?_
    apply mul_le_mul_of_nonneg_left _ c.property
    exact Seminorm.finset_sup_apply_le (apply_nonneg _ _) (fun i hi =>
      (hQB i F.val x hx).trans (Seminorm.le_finset_sup_apply (p := Q) hi))
  let s : R → Seminorm ℝ (Test (X := X × X) (I.prod I)) := fun x => p.comp (omaSlice x)
  have hB : BddAbove (range s) := Seminorm.bddAbove_range_iff.mpr fun F => by
    obtain ⟨Q, hQ, hq⟩ := hBound _ F.property
    exact ⟨Q F.val, by rintro _ ⟨x,rfl⟩; exact hq ⟨F,Subset.rfl⟩ x x.property⟩
  let q := ⨆ x : R, s x
  have hle (F : Test (X := X × X) (I.prod I)) {b : ℝ} (hb : 0 ≤ b)
      (h : ∀ x ∈ R, p (omaSlice x F) ≤ b) : q F ≤ b := by
    rw [show q = ⨆ x : R, s x from rfl, Seminorm.iSup_apply hB]
    exact Real.iSup_le (fun x => h x x.property) hb
  refine ⟨q, ?_, fun F x hx => (le_ciSup hB (⟨x,hx⟩ : R) : s ⟨x,hx⟩ ≤ q) F,
    fun F h => le_antisymm (hle F le_rfl (fun x hx => by simp [h x hx])) (apply_nonneg q F)⟩
  intro C hC
  obtain ⟨Q,hQ,hBoundQ⟩ := hBound C hC
  let L := omaStageMap (I := I.prod I) C
  let : TopologicalSpace (omaStage (I := I.prod I) C) := TopologicalSpace.induced L inferInstance
  let := omaStageAdd (I := I.prod I) C
  let q₁ : Seminorm ℝ (omaStage (I := I.prod I) C) := omaComp q (omaStage (I := I.prod I) C).subtype
  let q₂ : Seminorm ℝ (omaStage (I := I.prod I) C) := omaComp Q L
  change Continuous q₁
  have hL : Continuous L := continuous_induced_dom
  have hq₂ : Continuous q₂ := hQ.comp hL
  have hle' : q₁ ≤ q₂ := fun F => hle F.val (apply_nonneg Q _) (hBoundQ F)
  exact Seminorm.continuous_of_le hq₂ hle'

noncomputable abbrev OmaSc (S : Submodule ℝ (Smooth (X := X) I)) := S ⊓ testSubmodule (X := X) I

noncomputable def omaIn (S : Submodule ℝ (Smooth (X := X) I)) : OmaSc S →ₗ[ℝ] Test (X := X) I :=
  Submodule.inclusion inf_le_right

set_option maxHeartbeats 1500000 in
lemma omaControl (R : Set X) (hR : IsCompact R) (S : Submodule ℝ (Smooth (X := X) I)) :
    letI : TopologicalSpace S := TopologicalSpace.induced Subtype.val (smoothTopology (X := X) I)
    letI : TopologicalSpace (OmaSc S) := TopologicalSpace.induced (omaIn S) (testTopology (X := X) I)
    ∀ A : OmaSc S →L[ℝ] S, ∃ p : Seminorm ℝ (Test (X := X) I), OmaGood p ∧
      ∀ f x, x ∈ R → ‖(A f).val x‖ ≤ p (omaIn S f) := by
  intro A
  let : TopologicalSpace (Test (X := X) I) := testTopology (X := X) I
  let : TopologicalSpace (Smooth (X := X) I) := smoothTopology (X := X) I
  let : TopologicalSpace S := TopologicalSpace.induced Subtype.val (smoothTopology (X := X) I)
  let : TopologicalSpace (OmaSc S) := TopologicalSpace.induced (omaIn S) (testTopology (X := X) I)
  obtain ⟨P,hP,hEval⟩ := omaEval (I := I) R hR
  have hs : Continuous (fun f : S => f.val) := continuous_induced_dom
  have hL : Continuous (P.comp (S.subtype.comp A.toLinearMap)) := hP.comp (hs.comp A.continuous)
  obtain ⟨t,c,hbound⟩ := @omaBound (OmaSc S) (Test (X := X) I) _ _ _ _ _ (testTopology (X := X) I) _
    (omaTestFamily (I := I) (X := X)) (omaIn S) (P.comp (S.subtype.comp A.toLinearMap)) hL
  let F : {q : Seminorm ℝ (Test (X := X) I) // OmaGood q} → Seminorm ℝ (Test (X := X) I) := fun q => q.val
  let p := c • t.sup F
  refine ⟨p, ?_, fun f x hx => (hEval (A f).val x hx).trans (hbound f)⟩
  intro C hC
  let : TopologicalSpace (omaStage (I := I) C) := TopologicalSpace.induced (omaStageMap (I := I) C) inferInstance
  let := omaStageAdd (I := I) C
  change Continuous (fun f : omaStage (I := I) C => p f.val)
  let e : omaStage (I := I) C →ₗ[ℝ] Test (X := X) I := (omaStage (I := I) C).subtype
  let ps : {q : Seminorm ℝ (Test (X := X) I) // OmaGood q} → Seminorm ℝ (omaStage (I := I) C) := fun q => omaComp q.val e
  have hps (q : {q : Seminorm ℝ (Test (X := X) I) // OmaGood q}) : Continuous (ps q) := q.property C hC
  have hc := Seminorm.continuous_finsetSup (s := t) (p := ps) (fun q _ => hps q)
  have he : t.sup ps = omaComp (t.sup F) e :=
    @omaSupComp (omaStage (I := I) C) (Test (X := X) I) _ _ _ _ _ F t e
  rw [he] at hc
  exact hc.const_smul c

set_option maxHeartbeats 1500000 in
lemma omaTensors [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsLocallyFiniteMeasure μ]
    (S : Submodule ℝ (Smooth (X := X) I)) (A : OmaSc S →ₗ[ℝ] S) :
    ∃ (P : Submodule ℝ (Test (X := X × X) (I.prod I))) (B : P →ₗ[ℝ] (X → ℝ)),
      (∀ (f : OmaSc S) (h : Test (X := X) I), ∃ ht : tensorTest I h (omaIn S f) ∈ P,
        ∀ x, B ⟨tensorTest I h (omaIn S f),ht⟩ x = (A f).val x * h.val x) ∧
      (∀ F, Integrable (B F) μ) ∧
      (∀ F x, ∃ f : OmaSc S, omaIn S f = omaSlice x F.val ∧ B F x = (A f).val x) := by
  let T := {F : Test (X := X × X) (I.prod I) | ∃ (h : Test (X := X) I) (f : OmaSc S), F = tensorTest I h (omaIn S f)}
  let P := Submodule.span ℝ T
  have hT (h : Test (X := X) I) (f : OmaSc S) : tensorTest I h (omaIn S f) ∈ P := Submodule.subset_span ⟨h,f,rfl⟩
  have hslice (h : Test (X := X) I) (f : OmaSc S) (x : X) :
      omaSlice x (tensorTest I h (omaIn S f)) = omaIn S (h.val x • f) := by
    apply Subtype.ext
    ext y
    rfl
  have hin (x : X) : P ≤ (LinearMap.range (omaIn S)).comap (omaSlice x) := by
    apply Submodule.span_le.mpr
    rintro F ⟨h,f,rfl⟩
    exact ⟨h.val x • f, (hslice h f x).symm⟩
  have hm (x : X) (F : P) : (omaSlice x F.val).val ∈ S := by
    obtain ⟨f,hf⟩ : ∃ f, omaIn S f = omaSlice x F.val := hin x F.property
    rw [← hf]
    exact f.property.1
  let L (x : X) : P →ₗ[ℝ] OmaSc S := {
    toFun := fun F => ⟨(omaSlice x F.val).val, hm x F, (omaSlice x F.val).property⟩
    map_add' := by
      intro F G; apply Subtype.ext
      exact congrArg (fun z : Test (X := X) I => z.val) ((omaSlice x).map_add F.val G.val)
    map_smul' := by
      intro r F; apply Subtype.ext
      exact congrArg (fun z : Test (X := X) I => z.val) ((omaSlice x).map_smul r F.val) }
  let B : P →ₗ[ℝ] (X → ℝ) := LinearMap.pi fun x => (LinearMap.comp
    ({ toFun := fun f : S => f.val x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : S →ₗ[ℝ] ℝ)
    (A.comp (L x)))
  have he (h : Test (X := X) I) (f : OmaSc S) (x : X) :
      B ⟨tensorTest I h (omaIn S f), hT h f⟩ x = (A f).val x * h.val x := by
    have hL : L x ⟨tensorTest I h (omaIn S f), hT h f⟩ = h.val x • f := by
      apply Subtype.ext
      exact congrArg (fun z : Test (X := X) I => z.val) (hslice h f x)
    change (A (L x ⟨_,_⟩)).val x = _
    rw [hL, map_smul]
    exact mul_comm _ _
  refine ⟨P,B,fun f h => ⟨hT h f, he h f⟩, omaSpanInt B ?_, fun F x => ⟨L x F,rfl,rfl⟩⟩
  rintro F ⟨h,f,rfl⟩
  rw [show B ⟨tensorTest I h (omaIn S f),_⟩ = (fun x => (A f).val x * h.val x) from funext (he h f)]
  have hf : Continuous ((A f).val : X → ℝ) := (A f).val.contMDiff.continuous
  exact (hf.mul h.val.contMDiff.continuous).integrable_of_hasCompactSupport
    (h.property.of_isClosed_subset isClosed_closure tsupport_mul_subset_right)
end

section
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Euclidean n) M] [IsManifold (𝓡 n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

noncomputable def omaVolFun (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (Euclidean n)
    (fun x : M => TangentSpace (𝓡 n) x)) (x : M) (y : Euclidean n) : ℝ :=
  let e := chartAt (Euclidean n) x
  let d := mfderiv (𝓡 n) (𝓡 n) (e.symm : Euclidean n → M) y
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  Real.sqrt (Matrix.det (fun i j => g.inner (e.symm y) (d (b i)) (d (b j)) : Matrix (Fin n) (Fin n) ℝ))

lemma omaDensity (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (Euclidean n)
    (fun x : M => TangentSpace (𝓡 n) x)) (x : M) :
    ContinuousOn (omaVolFun g x) (chartAt (Euclidean n) x).target := by
  classical
  let e := chartAt (Euclidean n) x
  let : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Euclidean n) (fun x : M => TangentSpace (𝓡 n) x) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun b v w => rfl⟩⟩
  have hc (v : Euclidean n) : ContinuousOn (fun y => (⟨e.symm y, mfderiv (𝓡 n) (𝓡 n) (e.symm : Euclidean n → M) y v⟩ : TangentBundle (𝓡 n) M)) e.target := by
    have hd : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (e.symm : Euclidean n → M) e.target := contMDiffOn_chart_symm (I := 𝓡 n) (x := x)
    have ht := hd.continuousOn_tangentMapWithin (by exact_mod_cast (show (1 : ℕ∞) ≤ ⊤ from le_top)) (e.open_target.uniqueMDiffOn)
    have hp : Continuous (fun y => (⟨y,v⟩ : TangentBundle (𝓡 n) (Euclidean n))) :=
      (tangentBundleModelSpaceHomeomorph (𝓡 n)).symm.continuous.comp (continuous_id.prodMk continuous_const)
    apply (ht.comp hp.continuousOn (fun y hy => hy)).congr
    intro y hy
    change (⟨e.symm y, mfderiv _ _ _ y v⟩ : TangentBundle (𝓡 n) M) = ⟨e.symm y, mfderivWithin _ _ _ _ y v⟩
    rw [mfderivWithin_of_mem_nhds (e.open_target.mem_nhds hy)]
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let d := fun y => mfderiv (𝓡 n) (𝓡 n) (e.symm : Euclidean n → M) y
  let G : Euclidean n → Matrix (Fin n) (Fin n) ℝ := fun y i j => g.inner (e.symm y) (d y (b i)) (d y (b j))
  suffices ContinuousOn (fun y => (G y).det) e.target from Real.continuous_sqrt.comp_continuousOn this
  simp only [Matrix.det_apply]
  apply continuousOn_finsetSum
  intro σ hσ
  apply ContinuousOn.const_smul
  apply continuousOn_finsetProd
  intro i hi
  exact (hc _).inner_bundle (hc _)

lemma omaLocFin (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (Euclidean n)
    (fun x : M => TangentSpace (𝓡 n) x)) (μ : Measure M) (hμ : IsRiemannianVolume g μ) :
    IsLocallyFiniteMeasure μ := by
  constructor
  intro x
  let e := chartAt (Euclidean n) x
  have Hx : x ∈ e.source := mem_chart_source _ _
  have Hy : e x ∈ e.target := e.map_source Hx
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds Hy)
  let C := Metric.closedBall (e x) (r / 2)
  have hC : IsCompact C := isCompact_closedBall _ _
  have hCt : C ⊆ e.target := (Metric.closedBall_subset_ball (by linarith)).trans hrt
  let D := e.source ∩ e ⁻¹' C
  have hxD : D ∈ 𝓝 x := Filter.inter_mem (e.open_source.mem_nhds Hx)
    (e.continuousOn.continuousAt (e.open_source.mem_nhds Hx) (Metric.closedBall_mem_nhds _ (by positivity)))
  refine ⟨D,hxD,?_⟩
  have hd := hμ x
  change Measure.map (e : M → Euclidean n) (μ.restrict e.source) =
    ((volume : Measure (Euclidean n)).restrict e.target).withDensity (fun y => ENNReal.ofReal (omaVolFun g x y)) at hd
  have hm : AEMeasurable (e : M → Euclidean n) (μ.restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  have he : Measure.map (e : M → Euclidean n) (μ.restrict e.source) C = μ D := by
    rw [Measure.map_apply_of_aemeasurable hm hC.isClosed.measurableSet,
      Measure.restrict_apply' e.open_source.measurableSet, inter_comm]
  rw [← he, hd, withDensity_apply _ hC.isClosed.measurableSet]
  obtain ⟨B,hB⟩ := hC.bddAbove_image ((omaDensity g x).mono hCt)
  have hb : ∀ y ∈ C, ENNReal.ofReal (omaVolFun g x y) ≤ ENNReal.ofReal B :=
    fun y hy => ENNReal.ofReal_le_ofReal (hB (mem_image_of_mem _ hy))
  refine lt_of_le_of_lt (lintegral_mono_ae ((ae_restrict_iff' hC.isClosed.measurableSet).mpr (ae_of_all _ hb))) ?_
  rw [lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((Measure.restrict_le_self (s := e.target) (μ := volume) C).trans_lt hC.measure_lt_top)
end

set_option maxHeartbeats 3500000 in
theorem OMA.solution : type_of% @OMA.S_mo_450710.main := by
  classical
  intro n M t t2 sc ch mf ms bs g μ hμ S
  dsimp only
  refine ⟨⊤,?_⟩
  intro A
  let : IsLocallyFiniteMeasure μ := omaLocFin g μ hμ
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 n)
  let J := 𝓡 n
  let U := S.restrictScalars ℝ
  let : TopologicalSpace ↥(S.restrictScalars ℝ) := TopologicalSpace.induced Subtype.val (smoothTopology (X := M) (𝓡 n))
  let : TopologicalSpace ↥(S.restrictScalars ℝ ⊓ testSubmodule (X := M) (𝓡 n)) :=
    TopologicalSpace.induced (omaIn (S.restrictScalars ℝ)) (testTopology (X := M) (𝓡 n))
  let R := CompactExhaustion.choice M
  obtain ⟨D,hD,hsub,hDis,hcov,hsep⟩ := omaShell R
  obtain ⟨P,B,hT,hint,hB⟩ := omaTensors μ U A.toLinearMap
  choose p hp hpb using fun i => omaControl (I := J) (R i) (R.isCompact i) U A
  let W := fun i => closure (D i)
  have hW i : IsCompact (W i) := (R.isCompact i).of_isClosed_subset isClosed_closure
    (closure_minimal (hsub i) (R.isCompact i).isClosed)
  choose q hq hqb hqz using fun i => omaLift (I := J) (W i) (hW i) (p i) (hp i)
  let r := fun i => (μ.real (D i)).toNNReal • q i
  have hr i F : r i F = q i F * μ.real (D i) := by
    change (↑(μ.real (D i)).toNNReal : ℝ) * q i F = _
    rw [Real.coe_toNNReal _ (by positivity), mul_comm]
  have hrg (i : ℕ) : OmaGood (r i) := by
    intro C hC
    let : TopologicalSpace (omaStage (I := J.prod J) C) :=
      TopologicalSpace.induced (omaStageMap (I := J.prod J) C) (smoothTopology (X := M × M) (J.prod J))
    change Continuous (fun F : omaStage (I := J.prod J) C => r i F.val)
    have hc : Continuous (fun F : omaStage (I := J.prod J) C => q i F.val) := hq i C hC
    exact hc.const_smul (μ.real (D i)).toNNReal
  have hvanish (F : Test (X := M × M) (J.prod J)) i N
      (hF : Prod.fst '' tsupport (F.val : M × M → ℝ) ⊆ R N) (hn : N + 1 < i) : q i F = 0 := by
    apply hqz i F
    intro x hx
    have hs : D i ⊆ (interior (R (N+1)))ᶜ := fun y hy hi =>
      Set.disjoint_left.mp (hsep i (N+1) hn) (interior_subset hi) hy
    have hcl : W i ⊆ (interior (R (N+1)))ᶜ := closure_minimal hs isOpen_interior.isClosed_compl
    exact omaSlice_zero F (fun hxF => hcl hx (R.subset_interior_succ N (hF hxF)))
  have hz (C : Set (M × M)) (hC : IsCompact C) : ∃ N, ∀ i ≥ N,
      ∀ F : omaStage (I := J.prod J) C, r i F.val = 0 := by
    obtain ⟨N,hN⟩ := R.exists_superset_of_isCompact (hC.image continuous_fst)
    refine ⟨N+2, ?_⟩
    intro i hi F
    rw [hr, hvanish F.val i N ((Set.image_mono F.property).trans hN) (by omega), zero_mul]
  obtain ⟨Q,hQ,hQr⟩ := omaGoodSum r hrg hz
  let L : P →ₗ[ℝ] ℝ := {
    toFun := fun F => ∫ x, B F x ∂μ
    map_add' := fun F G => by rw [map_add]; exact integral_add (hint F) (hint G)
    map_smul' := fun c F => by rw [map_smul]; exact integral_smul c (B F) }
  have hb (F : P) : ‖L F‖ ≤ Q F.val := by
    rw [hQr]
    simp_rw [hr]
    apply omaDom μ R D hD hsub hDis hcov (fun i => q i F.val) (B F)
      (Prod.fst '' tsupport (F.val.val : M × M → ℝ)) (F.val.property.image continuous_fst) (hint F)
    · intro x hx
      obtain ⟨f,hf,hfx⟩ := hB F x
      have hef : omaIn U f = omaIn U 0 := hf.trans ((omaSlice_zero F.val hx).trans (map_zero _).symm)
      have hf0 : f = 0 := Subtype.ext (congrArg (fun v : Test (X := M) J => v.val) hef)
      rw [hfx, hf0, map_zero]
      rfl
    · intro i x hx
      obtain ⟨f,hf,hfx⟩ := hB F x
      rw [hfx]
      calc
        _ ≤ p i (omaIn U f) := hpb i f x (hsub i hx)
        _ = p i (omaSlice x F.val) := congrArg (p i) hf
        _ ≤ _ := hqb i F.val x (subset_closure hx)
    · exact hvanish F.val
  let : TopologicalSpace (Test (X := M × M) (J.prod J)) := testTopology (X := M × M) (J.prod J)
  let hFam := omaTestFamily (I := J.prod J) (X := M × M)
  let := hFam.toPolynormableSpace
  obtain ⟨K,hK,_⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm_real P L
    (hFam.continuous_seminorm ⟨Q,hQ⟩) (fun F => (Real.le_norm_self _).trans (hb F))
  refine ⟨K,Submodule.mem_top,?_⟩
  intro f h
  obtain ⟨hmem,hpair⟩ := hT f h
  change (∫ x, (A f).val x * h.val x ∂μ) = K (tensorTest J h (omaIn U f))
  rw [hK ⟨_,hmem⟩]
  exact integral_congr_ae (ae_of_all _ (fun x => (hpair x).symm))