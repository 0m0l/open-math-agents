import OMAStatements.S_mo_52170

open OMA.S_mo_52170
open Set Topology
open scoped BigOperators


namespace OMA.P_mo_52170

universe u v
variable {X Y Z W : Type u}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]

private abbrev TestFamily (X : Type u) [TopologicalSpace X] :=
  (S : CompHaus.{u}) × C(S, X)

private def evaluate :
    (Σ a : TestFamily X, a.1) → Kify X :=
  fun ⟨⟨_, f⟩, x⟩ => f x

private lemma continuous_evaluate :
    Continuous (evaluate : (Σ a : TestFamily X, a.1) → Kify X) :=
  continuous_coinduced_rng

lemma continuous_test (K : CompHaus.{u}) (f : C(K, X)) :
    @Continuous K (Kify X) _ instTopologicalSpaceKify f :=
  (continuous_sigma_iff.mp (continuous_evaluate (X := X))) ⟨K, f⟩

instance kify_cg : CompactlyGeneratedSpace (Kify X) :=
  uCompactlyGeneratedSpace_of_coinduced (continuous_evaluate (X := X)) rfl

lemma continuous_from_kify {A : Type u} {B : Type v} [TopologicalSpace A]
    [TopologicalSpace B] (f : Kify A → B)
    (h : ∀ (K : CompHaus.{u}) (g : C(K, A)),
      Continuous (fun k => f (g k))) :
    @Continuous (Kify A) B instTopologicalSpaceKify _ f :=
  continuous_from_compactlyGenerated (X := A) f h

lemma continuous_forget :
    @Continuous (Kify X) X instTopologicalSpaceKify _ id :=
  continuous_from_kify (A := X) (B := X) id (fun _ g => g.continuous)

lemma continuous_kify [CompactlyGeneratedSpace X] {f : X → Y} (hf : Continuous f) :
    @Continuous X (Kify Y) _ instTopologicalSpaceKify f := by
  refine continuous_from_compactlyGeneratedSpace (Y := Kify Y) f ?_
  intro K _ _ _ g hg
  exact continuous_test (CompHaus.of K) ⟨f ∘ g, hf.comp hg⟩

lemma kfst {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B] :
    @Continuous (Kify (A × B)) A instTopologicalSpaceKify _ Prod.fst :=
  Continuous.comp (X := Kify (A × B)) (Y := A × B) continuous_fst continuous_forget

lemma ksnd {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B] :
    @Continuous (Kify (A × B)) B instTopologicalSpaceKify _ Prod.snd :=
  Continuous.comp (X := Kify (A × B)) (Y := A × B) continuous_snd continuous_forget

lemma open_subtype_cg [CompactlyGeneratedSpace X] {s : Set X} (hs : IsOpen s) :
    CompactlyGeneratedSpace s := by
  refine compactlyGeneratedSpace_of_isOpen fun U hU => ?_
  rw [hs.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen]
  refine CompactlyGeneratedSpace.isOpen' (X := X) fun K _ _ _ g hg => ?_
  have hD : IsOpen (g ⁻¹' s) := hs.preimage hg
  have : LocallyCompactSpace (g ⁻¹' s) := hD.locallyCompactSpace
  rw [← image_val_preimage_restrictPreimage (f := g) (t := s) (u := U)]
  apply hD.isOpenMap_subtype_val
  refine CompactlyGeneratedSpace.isOpen' (X := g ⁻¹' s) fun L _ _ _ a ha => ?_
  exact hU L _ ((hg.comp continuous_subtype_val).subtype_mk _ |>.comp ha)

lemma compact_factor_cg [CompactlyGeneratedSpace X] [CompactSpace Y] [T2Space Y] :
    CompactlyGeneratedSpace (X × Y) := by
  apply compactlyGeneratedSpace_of_continuous_maps
  intro T _ f hf
  let c : X → C(Y, T) := fun x =>
    ⟨fun y => f (x, y), hf Y (fun y => (x, y)) (continuous_const.prodMk continuous_id)⟩
  have hc : Continuous c := by
    apply continuous_from_compactlyGeneratedSpace
    intro K _ _ _ g hg
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hf (K × Y) (Prod.map g id) (hg.prodMap continuous_id)
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨c, hc⟩

private lemma compact_hausdorff_locallyCompact [CompactSpace X] [T2Space X] :
    LocallyCompactSpace X :=
  inferInstance

lemma continuous_kprod_descend [CompactlyGeneratedSpace X] {q : X → Y}
    (hq : IsQuotientMap q) {f : Kify (Y × Z) → W}
    (hf : Continuous (fun p : Kify (X × Z) => f (q p.1, p.2))) :
    Continuous f := by
  refine continuous_from_kify (A := Y × Z) f fun K g => ?_
  let g₂ : K → Z := fun k => (g k).2
  have hg₂ : Continuous g₂ := continuous_snd.comp g.continuous
  have : LocallyCompactSpace (K : Type u) :=
    @compact_hausdorff_locallyCompact K _ K.is_compact K.is_hausdorff
  have h : Continuous (fun p : Y × K => f (p.1, g₂ p.2)) := by
    apply hq.continuous_lift_prod_left
    have : CompactlyGeneratedSpace (X × K) :=
      @compact_factor_cg X K _ _ ‹CompactlyGeneratedSpace X› K.is_compact K.is_hausdorff
    have hmap : @Continuous (X × K) (Kify (X × Z)) _ instTopologicalSpaceKify
        (Prod.map id g₂) :=
      continuous_kify (Y := X × Z) (continuous_id.prodMap hg₂)
    exact Continuous.comp (Y := Kify (X × Z)) hf hmap
  exact h.comp ((continuous_fst.comp g.continuous).prodMk continuous_id)

private noncomputable def descend {A B C : Type u}
    {q : A → B} (hq : Function.Surjective q) (f : A → C) (b : B) : C :=
  f (Classical.choose (hq b))

private lemma descend_apply {A B C : Type u} {q : A → B}
    (hq : Function.Surjective q) {f : A → C}
    (hf : ∀ x y, q x = q y → f x = f y) (a : A) :
    descend hq f (q a) = f a :=
  hf _ _ (Classical.choose_spec (hq (q a)))

private lemma separates_on_open {s : Set X} (hs : IsOpen s) {f : s → Y}
    [T2Space Y] (hf : Continuous f) {x y : s} (hxy : f x ≠ f y) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x.val ∈ U ∧ y.val ∈ V ∧ Disjoint U V := by
  obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := separated_by_continuous hf hxy
  exact ⟨Subtype.val '' U, Subtype.val '' V, hs.isOpenMap_subtype_val _ hU,
    hs.isOpenMap_subtype_val _ hV, mem_image_of_mem _ hx, mem_image_of_mem _ hy,
    disjoint_image_of_injective Subtype.val_injective hd⟩

section JoinBundle

variable {G : Type u} [Group G] [TopologicalSpace G] {n : ℕ}

omit [Group G] in
lemma joinQuotient : IsQuotientMap (joinMk : Parameters G n → Join G n) :=
  isQuotientMap_quotient_mk'

lemma baseQuotient : IsQuotientMap (baseMk : Parameters G n → Base G n) :=
  isQuotientMap_quotient_mk'

lemma projQuotient : IsQuotientMap (proj : Join G n → Base G n) :=
  joinQuotient.of_comp_isQuotientMap baseQuotient

omit [TopologicalSpace G] in
lemma act_mk (x : Parameters G n) (g : G) :
    act (joinMk x) g = joinMk (translate x g) := rfl

omit [TopologicalSpace G] in
lemma proj_mk (x : Parameters G n) : proj (joinMk x) = baseMk x := rfl

lemma proj_act (x : Join G n) (g : G) : proj (act x g) = proj x := by
  obtain ⟨p, rfl⟩ := joinQuotient.surjective x
  change baseMk (translate p g) = baseMk p
  exact @Quotient.sound _ (orbitRel G n) _ _ ⟨rfl, g⁻¹, fun i _ => mul_inv_cancel_right ..⟩

omit [Group G] in
lemma continuous_weights : Continuous (weights : Parameters G n → Weights n) :=
  kfst (A := Weights n) (B := Fin (n + 1) → G)

omit [Group G] in
lemma continuous_label (i : Fin (n + 1)) :
    Continuous (fun p : Parameters G n => labels p i) :=
  Continuous.comp (X := Parameters G n) (continuous_apply i)
    (ksnd (A := Weights n) (B := Fin (n + 1) → G))

lemma continuous_baseWeights : Continuous (baseWeights : Base G n → Weights n) :=
  baseQuotient.continuous_iff.2 continuous_weights

lemma chart_open (i : Fin (n + 1)) : IsOpen (chart (G := G) i) :=
  isOpen_lt continuous_const ((continuous_apply i).comp
    (continuous_subtype_val.comp continuous_baseWeights))

lemma chartTotal_open (i : Fin (n + 1)) : IsOpen (chartTotal (G := G) i) :=
  (chart_open i).preimage projQuotient.continuous

omit [TopologicalSpace G] in
lemma chart_cover (b : Base G n) : ∃ i : Fin (n + 1), b ∈ chart i := by
  let t := baseWeights b
  change ∃ i, 0 < t.val i
  by_contra! h
  have hz : ∀ i, t.val i = 0 := fun i => le_antisymm (h i) (t.property.1 i)
  have hs := t.property.2
  simp [hz] at hs

abbrev RawChart (G : Type u) [Group G] {n : ℕ} (i : Fin (n + 1)) :=
  {p : Parameters G n // 0 < (weights p).val i}

abbrev rawToTotal (i : Fin (n + 1)) : RawChart G i → chartTotal (G := G) i :=
  (chartTotal i).restrictPreimage joinMk

abbrev rawToBase (i : Fin (n + 1)) : RawChart G i → chart (G := G) i :=
  (chart i).restrictPreimage baseMk

lemma quotient_rawToTotal (i : Fin (n + 1)) : IsQuotientMap (rawToTotal (G := G) i) :=
  joinQuotient.restrictPreimage_isOpen (chartTotal_open i)

lemma quotient_rawToBase (i : Fin (n + 1)) : IsQuotientMap (rawToBase (G := G) i) :=
  baseQuotient.restrictPreimage_isOpen (chart_open i)

noncomputable def chartLabel (i : Fin (n + 1)) : chartTotal (G := G) i → G :=
  descend (quotient_rawToTotal i).surjective (fun p => labels p.val i)

lemma chartLabel_mk (i : Fin (n + 1)) (p : RawChart G i) :
    chartLabel i (rawToTotal i p) = labels p.val i := by
  apply descend_apply
  intro a b h
  have h' := @Quotient.exact _ (joinRel G n) a.val b.val (congrArg Subtype.val h)
  exact h'.2 i a.property

lemma continuous_chartLabel (i : Fin (n + 1)) :
    Continuous (chartLabel (G := G) i) := by
  apply (quotient_rawToTotal i).continuous_iff.2
  simpa only [Function.comp_def, chartLabel_mk] using
    (continuous_label (G := G) i).comp (continuous_subtype_val (p := fun p =>
      0 < (weights p).val i))

def normalize (i : Fin (n + 1)) (p : Parameters G n) : Parameters G n :=
  translate p (labels p i)⁻¹

omit [TopologicalSpace G] in
lemma normalize_eq (i : Fin (n + 1)) (p q : RawChart G i)
    (h : baseMk p.val = baseMk q.val) :
    joinMk (normalize i p.val) = joinMk (normalize i q.val) := by
  obtain ⟨ht, g, hg⟩ := @Quotient.exact _ (orbitRel G n) p.val q.val h
  refine @Quotient.sound _ (joinRel G n) _ _ ⟨ht, fun j hj => ?_⟩
  change labels p.val j * (labels p.val i)⁻¹ =
    labels q.val j * (labels q.val i)⁻¹
  rw [← hg j hj, ← hg i p.property, mul_inv_rev]
  group

noncomputable def chartSection (i : Fin (n + 1)) : chart (G := G) i → Join G n :=
  descend (quotient_rawToBase i).surjective (fun p => joinMk (normalize i p.val))

lemma chartSection_mk (i : Fin (n + 1)) (p : RawChart G i) :
    chartSection i (rawToBase i p) = joinMk (normalize i p.val) := by
  apply descend_apply
  intro a b h
  exact normalize_eq i a b (congrArg Subtype.val h)

lemma proj_chartSection (i : Fin (n + 1)) (b : chart (G := G) i) :
    proj (chartSection i b) = b.val := by
  obtain ⟨p, rfl⟩ := (quotient_rawToBase i).surjective b
  rw [chartSection_mk]
  exact proj_act (joinMk p.val) (labels p.val i)⁻¹

lemma join_t2 [T2Space G] : T2Space (Join G n) := by
  constructor
  intro x y hxy
  obtain ⟨p, rfl⟩ := joinQuotient.surjective x
  obtain ⟨q, rfl⟩ := joinQuotient.surjective y
  by_cases ht : weights p = weights q
  · obtain ⟨i, hi, hne⟩ : ∃ i, 0 < (weights p).val i ∧ labels p i ≠ labels q i := by
      by_contra! h
      exact hxy (@Quotient.sound _ (joinRel G n) p q ⟨ht, h⟩)
    have hq : 0 < (weights q).val i := ht ▸ hi
    apply separates_on_open (chartTotal_open i) (continuous_chartLabel i)
      (x := rawToTotal i ⟨p, hi⟩) (y := rawToTotal i ⟨q, hq⟩)
    simpa only [chartLabel_mk]
  · exact separated_by_continuous (continuous_baseWeights.comp projQuotient.continuous) ht

section ContinuousGroup

variable [IsTopologicalGroup G]

lemma continuous_act : Continuous (fun p : Kify (Join G n × G) => act p.1 p.2) := by
  refine continuous_kprod_descend (q := @joinMk G n)
    (f := fun p : Kify (Join G n × G) => act p.1 p.2) joinQuotient ?_
  change Continuous (fun p : Kify (Parameters G n × G) => joinMk (translate p.1 p.2))
  apply joinQuotient.continuous.comp
  refine continuous_kify (Y := Weights n × (Fin (n + 1) → G))
    (f := fun p : Kify (Parameters G n × G) => translate p.1 p.2) ?_
  have hfst : Continuous (fun p : Kify (Parameters G n × G) => p.1) :=
    kfst (A := Parameters G n) (B := G)
  have hsnd : Continuous (fun p : Kify (Parameters G n × G) => p.2) :=
    ksnd (A := Parameters G n) (B := G)
  refine Continuous.prodMk (Z := Kify (Parameters G n × G))
    (Continuous.comp (Y := Parameters G n) continuous_weights hfst) ?_
  exact continuous_pi fun i => (Continuous.comp (Y := Parameters G n)
    (continuous_label i) hfst).mul hsnd

lemma continuous_chartSection (i : Fin (n + 1)) :
    Continuous (chartSection (G := G) i) := by
  apply (quotient_rawToBase i).continuous_iff.2
  have hOpen : IsOpen {p : Parameters G n | 0 < (weights p).val i} :=
    (chart_open i).preimage baseQuotient.continuous
  have : CompactlyGeneratedSpace (RawChart G i) :=
    open_subtype_cg hOpen
  have h : Continuous (fun p : RawChart G i => joinMk (normalize i p.val)) := by
    apply joinQuotient.continuous.comp
    refine continuous_kify (Y := Weights n × (Fin (n + 1) → G))
      (f := fun p : RawChart G i => normalize i p.val) ?_
    exact (continuous_weights.comp continuous_subtype_val).prodMk
      (continuous_pi fun j => ((continuous_label j).comp continuous_subtype_val).mul
        ((continuous_label i).comp continuous_subtype_val).inv)
  simpa only [Function.comp_def, chartSection_mk] using h

lemma base_t2 [T2Space G] : T2Space (Base G n) := by
  have : T2Space (Join G n) := join_t2
  constructor
  intro x y hxy
  by_cases ht : baseWeights x = baseWeights y
  · obtain ⟨i, hi⟩ := chart_cover x
    have hj : y ∈ chart i := by
      change 0 < (baseWeights x).val i at hi
      change 0 < (baseWeights y).val i
      rwa [← ht]
    apply separates_on_open (chart_open i) (continuous_chartSection i)
      (x := ⟨x, hi⟩) (y := ⟨y, hj⟩)
    intro h
    exact hxy (by simpa only [proj_chartSection] using congrArg proj h)
  · exact separated_by_continuous continuous_baseWeights ht

noncomputable def chartPair (i : Fin (n + 1)) (x : chartTotal (G := G) i) :
    Kify ((chart (G := G) i) × G) :=
  (⟨proj x.val, x.property⟩, chartLabel i x)

noncomputable def chartBack (i : Fin (n + 1)) (p : Kify ((chart (G := G) i) × G)) :
    chartTotal (G := G) i :=
  ⟨act (chartSection i p.1) p.2, by
    change proj (act (chartSection i p.1) p.2) ∈ chart i
    rw [proj_act, proj_chartSection]
    exact p.1.property⟩

omit [IsTopologicalGroup G] in
lemma chartBack_pair (i : Fin (n + 1)) (x : chartTotal (G := G) i) :
    chartBack i (chartPair i x) = x := by
  obtain ⟨p, rfl⟩ := (quotient_rawToTotal i).surjective x
  apply Subtype.ext
  change act (chartSection i (rawToBase i p)) (chartLabel i (rawToTotal i p)) = joinMk p.val
  rw [chartSection_mk, chartLabel_mk, act_mk]
  refine @Quotient.sound _ (joinRel G n) _ _ ⟨rfl, fun j _ => ?_⟩
  exact inv_mul_cancel_right (labels p.val j) (labels p.val i)

omit [IsTopologicalGroup G] in
lemma chartPair_back (i : Fin (n + 1)) (p : Kify ((chart (G := G) i) × G)) :
    chartPair i (chartBack i p) = p := by
  apply Prod.ext
  · apply Subtype.ext
    change proj (act (chartSection i p.1) p.2) = p.1.val
    rw [proj_act, proj_chartSection]
  · obtain ⟨a, ha⟩ := (quotient_rawToBase i).surjective p.1
    have he : chartSection i p.1 = joinMk (normalize i a.val) := by rw [← ha, chartSection_mk]
    let b : RawChart G i := ⟨translate (normalize i a.val) p.2, a.property⟩
    have hb : chartBack i p = rawToTotal i b := by
      apply Subtype.ext
      change act (chartSection i p.1) p.2 = joinMk b.val
      rw [he, act_mk]
    change chartLabel i (chartBack i p) = p.2
    rw [hb, chartLabel_mk]
    change (labels a.val i * (labels a.val i)⁻¹) * p.2 = p.2
    simp

noncomputable def chartHomeo (i : Fin (n + 1)) :
    chartTotal (G := G) i ≃ₜ Kify ((chart (G := G) i) × G) where
  toFun := chartPair i
  invFun := chartBack i
  left_inv := chartBack_pair i
  right_inv := chartPair_back i
  continuous_toFun := by
    have : CompactlyGeneratedSpace (chartTotal (G := G) i) :=
      open_subtype_cg (chartTotal_open i)
    refine continuous_kify (Y := (chart (G := G) i) × G) (f := chartPair i) ?_
    exact ((projQuotient.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_chartLabel i)
  continuous_invFun := by
    apply Continuous.subtype_mk
    have h : Continuous (fun p : Kify ((chart (G := G) i) × G) =>
        (chartSection i p.1, p.2)) :=
      Continuous.prodMk (Z := Kify ((chart (G := G) i) × G))
        ((continuous_chartSection i).comp (kfst (A := chart (G := G) i) (B := G)))
        (ksnd (A := chart (G := G) i) (B := G))
    exact Continuous.comp (Y := Kify (Join G n × G)) continuous_act
      (continuous_kify (Y := Join G n × G) h)

lemma chartHomeo_equivariant (i : Fin (n + 1)) (x : chartTotal (G := G) i) (g : G) :
    ∃ y : chartTotal (G := G) i, y.val = act x.val g ∧
      chartHomeo i y = ((chartHomeo i x).1, (chartHomeo i x).2 * g) := by
  obtain ⟨p, rfl⟩ := (quotient_rawToTotal i).surjective x
  let q : RawChart G i := ⟨translate p.val g, p.property⟩
  refine ⟨rawToTotal i q, rfl, ?_⟩
  apply Prod.ext
  · apply Subtype.ext
    exact proj_act (joinMk p.val) g
  · change chartLabel i (rawToTotal i q) = chartLabel i (rawToTotal i p) * g
    rw [chartLabel_mk, chartLabel_mk]
    rfl

end ContinuousGroup
end JoinBundle

end OMA.P_mo_52170

theorem OMA.solution : type_of% @OMA.S_mo_52170.main := by
  intro G _ _ _ _ _ n
  open OMA.P_mo_52170 in
  exact ⟨inferInstance, inferInstance, join_t2, base_t2, projQuotient, continuous_act,
    chart_cover, fun i => ⟨chart_open i, chartTotal_open i, chartHomeo i,
      fun _ => rfl, chartHomeo_equivariant i⟩⟩
