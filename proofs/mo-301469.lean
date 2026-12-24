import OMAStatements.S_mo_301469

open OMA.S_mo_301469
open Set Function Filter Topology
open scoped ContDiff BigOperators

private theorem dc {X : Type*} {D : Set (X → ℝ)} (h : IsDifferentialStructure D)
    {ι : Type*} [Fintype ι] (g : (ι → ℝ) → ℝ) (hg : ContDiff ℝ ∞ g)
    (f : ι → D) : (fun x => g (fun i => (f i).val x)) ∈ D := by
  let e := Fintype.equivFin ι
  have he : ContDiff ℝ ∞ (fun z : Fin (Fintype.card ι) → ℝ => g (fun i => z (e i))) :=
    hg.comp (contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ (e i))
  simpa [e] using h.1 _ _ he (fun i => f (e.symm i))

private theorem dcont {X : Type*} {D : Set (X → ℝ)} (f : D) :
    @Continuous X ℝ (initialTopology D) _ f.val :=
  continuous_iff_le_induced.mpr (iInf_le _ f)

private theorem dlocal {X : Type*} {D : Set (X → ℝ)} (h : IsDifferentialStructure D)
    (f : X → ℝ) (hf : ∀ x, ∃ g : D, f =ᶠ[@nhds X (initialTopology D) x] g.val) :
    f ∈ D := by
  letI := initialTopology D
  apply h.2
  intro x
  obtain ⟨g, hg⟩ := hf x.val
  obtain ⟨V, hV, ho, hx⟩ := mem_nhds_iff.mp hg
  exact ⟨V, subset_univ _, g.val, ho, hx, g.property, fun y => hV y.property⟩

private theorem dbump {X : Type*} {D : Set (X → ℝ)} (h : IsDifferentialStructure D)
    (x : X) {W : Set X} (hW : W ∈ @nhds X (initialTopology D) x) :
    ∃ f : D, (∀ y, 0 ≤ f.val y) ∧ 0 < f.val x ∧ support f.val ⊆ W := by
  letI := initialTopology D
  have hb : (𝓝 x).HasBasis
      (fun p : Σ I : Set D, I → ℝ => p.1.Finite ∧ ∀ i : p.1, 0 < p.2 i)
      (fun p => ⋂ i : p.1, (i.val.val) ⁻¹' Metric.ball (i.val.val x) (p.2 i)) := by
    change (@nhds X (⨅ g : D, TopologicalSpace.induced g.val inferInstance) x).HasBasis _ _
    rw [nhds_iInf]
    simp_rw [nhds_induced]
    exact HasBasis.iInf (fun i : D => Metric.nhds_basis_ball.comap i.val)
  obtain ⟨⟨I,r⟩, ⟨hI,hr⟩, hsub⟩ := hb.mem_iff.mp hW
  letI := hI.fintype
  let g : (I → ℝ) → ℝ := fun z => ∏ i, Real.smoothTransition ((r i)^2 - (z i - i.val.val x)^2)
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_prod
    intro i hi
    exact Real.smoothTransition.contDiff.comp (by fun_prop)
  let f : D := ⟨_, dc h g hg (fun i : I => i.val)⟩
  refine ⟨f, fun y => Finset.prod_nonneg (fun i _ => Real.smoothTransition.nonneg _), ?_, ?_⟩
  · apply Finset.prod_pos
    intro i hi
    apply Real.smoothTransition.pos_of_pos
    dsimp
    simp [sq_pos_of_pos (hr i)]
  · intro y hy
    apply hsub
    apply mem_iInter.mpr
    intro i
    have hne : Real.smoothTransition ((r i)^2 - (i.val.val y - i.val.val x)^2) ≠ 0 := by
      intro hz
      apply hy
      exact Finset.prod_eq_zero (Finset.mem_univ i) hz
    have hp := not_le.mp (mt Real.smoothTransition.zero_of_nonpos hne)
    change dist (i.val.val y) (i.val.val x) < r i
    rw [Real.dist_eq, abs_lt]
    constructor <;> nlinarith [sq_nonneg (i.val.val y - i.val.val x), hr i]

private theorem dsum {X : Type*} {D : Set (X → ℝ)} (h : IsDifferentialStructure D)
    {α : Type*} (f : α → D)
    (hf : @LocallyFinite α X (initialTopology D) (fun i => support (f i).val)) :
    (fun x => ∑ᶠ i, (f i).val x) ∈ D := by
  classical
  letI := initialTopology D
  apply dlocal h
  intro x
  obtain ⟨V,hV,hfin⟩ := hf x
  let T := hfin.toFinset
  let g : (T → ℝ) → ℝ := fun z => ∑ i, z i
  have hg : ContDiff ℝ ∞ g := by
    apply ContDiff.sum
    intro i hi
    exact contDiff_apply ℝ ℝ i
  refine ⟨⟨_, dc h g hg (fun i : T => f i.val)⟩, ?_⟩
  filter_upwards [hV] with y hy
  change (∑ᶠ i, (f i).val y) = ∑ i : T, (f i.val).val y
  rw [finsum_eq_sum_of_support_subset _ (s := T)]
  · exact (Finset.sum_attach _ _).symm
  · intro i hi
    exact hfin.mem_toFinset.mpr ⟨y, hi, hy⟩

private theorem dbinary {X : Type*} {D : Set (X → ℝ)} (h : IsDifferentialStructure D)
    (f g : D) : (fun x => f.val x * g.val x) ∈ D := by
  simpa using h.1 2 (fun z => z 0 * z 1) (by fun_prop) ![f,g]

private theorem dinv {X : Type*} {D : Set (X → ℝ)} (h : IsDifferentialStructure D)
    (f : D) (hf : ∀ x, 0 < f.val x) : (fun x => (f.val x)⁻¹) ∈ D := by
  letI := initialTopology D
  apply dlocal h
  intro x
  let a := f.val x / 2
  have ha : 0 < a := by dsimp [a]; linarith [hf x]
  let g : ℝ → ℝ := fun t => t / (t^2 + Real.smoothTransition (a-t))
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_id.div
    · exact (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => t^2)).add
        (Real.smoothTransition.contDiff.comp (by fun_prop))
    · intro t
      have hn := Real.smoothTransition.nonneg (a-t)
      by_cases ht : t = 0
      · simp [ht, (Real.smoothTransition.pos_of_pos ha).ne']
      · exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht) hn)
  refine ⟨⟨_, h.1 1 (fun z => g (z 0)) (hg.comp (contDiff_apply ℝ ℝ 0)) (fun _ => f)⟩, ?_⟩
  have hev : ∀ᶠ y in 𝓝 x, a < f.val y :=
    (dcont f).continuousAt.eventually (lt_mem_nhds (show a < f.val x by dsimp [a]; linarith [hf x]))
  filter_upwards [hev] with y hy
  change (f.val y)⁻¹ = g (f.val y)
  dsimp [g]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : a - f.val y ≤ 0), add_zero]
  field_simp [(hf y).ne']

theorem OMA.solution : type_of% @OMA.S_mo_301469.main := by
  intro X D h hl hs ht
  letI := initialTopology D
  letI : LocallyCompactSpace X := hl
  letI : SecondCountableTopology X := hs
  letI : T2Space X := ht
  classical
  intro ι U hU hcov
  have basis : ∀ x : X, (𝓝 x).HasBasis
      (fun f : D => (∀ y, 0 ≤ f.val y) ∧ 0 < f.val x ∧ ∃ i, closure (support f.val) ⊆ (U i : Set X))
      (fun f => support f.val) := by
    intro x
    apply hasBasis_iff.mpr
    intro W
    constructor
    · intro hW
      obtain ⟨i, hi⟩ := hcov x
      obtain ⟨V, hV, hcl⟩ := (hasBasis_nhds_closure x).mem_iff.mp ((U i).isOpen.mem_nhds hi)
      obtain ⟨f, hn, hp, hf⟩ := dbump h x (inter_mem hW hV)
      exact ⟨f, ⟨hn,hp,i,(closure_mono (hf.trans inter_subset_right)).trans hcl⟩, hf.trans inter_subset_left⟩
    · rintro ⟨f, ⟨hn,hp,-⟩, hsub⟩
      exact mem_of_superset ((isOpen_ne_fun (dcont f) continuous_const).mem_nhds hp.ne') hsub
  obtain ⟨α,c,f,hf,hcover,hlf⟩ := refinement_of_locallyCompact_sigmaCompact_of_nhds_basis basis
  choose j hj using fun k => (hf k).2.2
  let b : α → D := f
  let total : D := ⟨_, dsum h b hlf⟩
  have pos : ∀ x, 0 < total.val x := by
    intro x
    obtain ⟨k,hk⟩ := mem_iUnion.mp (show x ∈ ⋃ k, support (b k).val by rw [hcover]; trivial)
    exact (lt_of_le_of_ne ((hf k).1 x) (Ne.symm hk)).trans_le
      (single_le_finsum k (hlf.point_finite x) (fun k => (hf k).1 x))
  let w : ι → D := fun i => ⟨_, dsum h (fun k : {k // j k = i} => b k.val)
    (hlf.comp_injective Subtype.val_injective)⟩
  let p : ι → D := fun i => ⟨_, dbinary h (w i) ⟨_, dinv h total pos⟩⟩
  let K : ι → Set X := fun i => ⋃ k : {k // j k = i}, closure (support (b k.val).val)
  have hzero : ∀ i x, x ∉ K i → (p i).val x = 0 := by
    intro i x hx
    have hz : ∀ k : {k // j k = i}, (b k.val).val x = 0 := by
      intro k
      by_contra hn
      exact hx (mem_iUnion.mpr ⟨k, subset_closure hn⟩)
    change (∑ᶠ k : {k // j k = i}, (b k.val).val x) * (total.val x)⁻¹ = 0
    simp [hz]
  have sumw : ∀ x, (∑ᶠ i, (w i).val x) = total.val x := by
    intro x
    let T := (hlf.point_finite x).toFinset
    have hT : ∀ k, (b k).val x ≠ 0 → k ∈ T := fun k hk => (Finite.mem_toFinset _).mpr hk
    have hw : ∀ i, (w i).val x = ∑ k ∈ T with j k = i, (b k).val x := by
      intro i
      change (∑ᶠ k : {k // j k = i}, (b k.val).val x) = _
      rw [finsum_eq_sum_of_support_subset _ (s := T.subtype (fun k => j k = i))]
      · exact Finset.sum_subtype_eq_sum_filter (fun k => (b k).val x)
      · intro k hk
        exact Finset.mem_subtype.mpr (hT _ hk)
    change (∑ᶠ i, (w i).val x) = ∑ᶠ k, (b k).val x
    rw [finsum_eq_sum_of_support_subset _ (s := T.image j),
      finsum_eq_sum_of_support_subset _ (s := T)]
    · simp_rw [hw]
      exact Finset.sum_fiberwise_of_maps_to (fun k hk => Finset.mem_image_of_mem j hk) _
    · exact fun k hk => hT k hk
    · intro i hi
      by_contra hn
      apply hi
      change (w i).val x = 0
      rw [hw]
      apply Finset.sum_eq_zero
      intro k hk
      exact False.elim (hn (Finset.mem_image.mpr ⟨k,(Finset.mem_filter.mp hk).1,(Finset.mem_filter.mp hk).2⟩))
  let φ : ι → AdditiveSheafEndomorphism D := fun i => by
    let app : ∀ V : OpenDomain D, Section D V → Section D V := fun V s => by
      refine ⟨fun x => (p i).val x.val * s.val x, ?_⟩
      intro x
      obtain ⟨V',hV',g,ho,hx,hg,he⟩ := s.property x
      refine ⟨V',hV',_,ho,hx,dbinary h (p i) ⟨g,hg⟩,?_⟩
      intro y
      simp [he y]
    refine ⟨app, ?_, ?_⟩
    · intro V f g k he x
      change (p i).val x.val * k.val x = (p i).val x.val * f.val x + (p i).val x.val * g.val x
      rw [he x, mul_add]
    · intro V U hVU f g he x
      change (p i).val x.val * g.val x = (p i).val x.val * f.val ⟨x.val,hVU x.property⟩
      rw [he x]
  refine ⟨K, φ, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(hlf.closure.comp_injective Subtype.val_injective).isClosed_iUnion (fun _ => isClosed_closure),
      iUnion_subset fun k => by simpa only [k.property] using hj k.val⟩
  · intro i V s x hx
    change (p i).val x.val * s.val x = 0
    rw [hzero i x.val hx, zero_mul]
  · intro V s x
    change (∑ᶠ i, ((w i).val x.val * (total.val x.val)⁻¹) * s.val x) = s.val x
    rw [← finsum_mul, ← finsum_mul, sumw, mul_inv_cancel₀ (pos x.val).ne', one_mul]
