import OMAStatements.S_mo_333725

-- Credit: @shalunov
-- D. S. Lipham, Polish transversals, MathOverflow 333725.
-- Earlier desk notes by @perturbedmuffin and @isaiahadams7 identify the
-- generic-ergodic case. The positive Kelley case below works directly
-- with compact connected subsets and the Baire property. H2 is needed
-- only in the absence of local continuum movement and generic ergodicity.

namespace OMA.R_mo_333725_R1
open Set Topology Filter MeasureTheory OMA.S_mo_333725

lemma composant_self {Y : Type} [TopologicalSpace Y] [Nontrivial Y] (x : Y) : x ∈ composant x :=
  mem_sUnion.mpr ⟨{x}, ⟨⟨isCompact_singleton, isConnected_singleton⟩, singleton_ne_univ x,
    mem_singleton x⟩, mem_singleton x⟩

lemma composant_swap {Y : Type} [TopologicalSpace Y] {x y : Y}
    (hy : y ∈ composant x) : x ∈ composant y := by
  obtain ⟨K, ⟨hc, hp, hx⟩, hy⟩ := mem_sUnion.mp hy
  exact mem_sUnion.mpr ⟨K, ⟨hc, hp, hy⟩, hx⟩

lemma composant_trans {Y : Type} [TopologicalSpace Y] (hind : Indecomposable Y)
    {x y z : Y} (hy : y ∈ composant x) (hz : z ∈ composant y) : z ∈ composant x := by
  obtain ⟨K, ⟨hK, hKne, hxK⟩, hyK⟩ := mem_sUnion.mp hy
  obtain ⟨L, ⟨hL, hLne, hyL⟩, hzL⟩ := mem_sUnion.mp hz
  have hp : K ∪ L ≠ univ := fun he ↦ (hind _ _ hK hL he).elim hKne hLne
  exact mem_sUnion.mpr ⟨K ∪ L, ⟨⟨hK.1.union hL.1, hK.2.union ⟨y, hyK, hyL⟩ hL.2⟩,
    hp, Or.inl hxK⟩, Or.inr hzL⟩

/-- In a dense Baire subspace, every nonempty ambient open trace is
nonmeagre in the ambient space. -/
lemma nonmeagre_trace {Y : Type} [TopologicalSpace Y] {X U : Set Y}
    (hd : Dense X) [BaireSpace X] (ho : IsOpen U) (hn : U.Nonempty) : ¬ IsMeagre (X ∩ U) := by
  intro h
  obtain ⟨S, hSo, hSd, hSc, hsub⟩ := mem_residual_iff.mp h
  let v : X → Y := Subtype.val
  have hpre (D : Set Y) (hD : IsOpen D) (hdD : Dense D) : Dense (v ⁻¹' D) := by
    rw [dense_iff_inter_open]
    intro W hW hnW
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hW
    obtain ⟨w, hw⟩ := hnW
    obtain ⟨_, hp⟩ := hdD.inter_open_nonempty V hV ⟨v w, hw⟩
    obtain ⟨x, ⟨hxV,hxD⟩,hx⟩ := hd.inter_open_nonempty (V ∩ D) (hV.inter hD) ⟨_,hp⟩
    exact ⟨⟨x,hx⟩, hxV, hxD⟩
  have hall : Dense (⋂ D ∈ S, v ⁻¹' D) :=
    dense_biInter_of_isOpen (fun D hD ↦ (hSo D hD).preimage continuous_subtype_val)
      hSc (fun D hD ↦ hpre D (hSo D hD) (hSd D hD))
  obtain ⟨a, haU, haX⟩ := hd.inter_open_nonempty U ho hn
  obtain ⟨w, hwU, hwS⟩ := hall.inter_open_nonempty (v ⁻¹' U) (ho.preimage continuous_subtype_val)
    ⟨⟨a, haX⟩, haU⟩
  exact hsub (mem_sInter.mpr fun D hD ↦ mem_iInter.mp (mem_iInter.mp hwS D) hD) ⟨w.2, hwU⟩

/-- A dense Polish subspace is Borel by Lusin–Souslin. Its Baire property
and the nonmeagreness of all open traces force it to be comeagre. -/
lemma residual_of_dense_polish {Y : Type} [TopologicalSpace Y] [T2Space Y] (X : Set Y)
    [PolishSpace X] (hd : Dense X) : X ∈ residual Y := by
  borelize Y
  have hXm : MeasurableSet X := by
    simpa only [Subtype.range_coe] using
      measurableSet_range_of_continuous_injective (continuous_subtype_val : Continuous ((↑) : X → Y))
        Subtype.val_injective
  obtain ⟨D,hDo,he⟩ := hXm.residualEq_isOpen
  rw [Filter.eventuallyEq_set] at he
  have hDd : Dense D := by
    rw [dense_iff_inter_open]
    intro W hW hnW
    by_contra hempty
    apply nonmeagre_trace hd hW hnW
    change ∀ᶠ z in residual Y, z ∉ X ∩ W
    filter_upwards [he] with z hz
    exact fun h ↦ hempty ⟨z,h.2,hz.mp h.1⟩
  filter_upwards [residual_of_dense_open hDo hDd, he] with z hz hez
  exact hez.mpr hz

/-- For a partial transversal, Lusin–Souslin makes the projection that
saturates an open trace Borel, since each parameter has at most one
witness in the transversal. -/
lemma lift_trace {Y : Type} [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [CompactSpace Y] [Nontrivial Y] (hind : Indecomposable Y) (X : Set Y) [PolishSpace X]
    (hgraph : @MeasurableSet (Y × Y) (borel (Y × Y)) {p | p.2 ∈ composant p.1})
    (hunique : ∀ (p : Y) (x y : X), x.val ∈ composant p → y.val ∈ composant p → x = y)
    (U : Set Y) (hU : IsOpen U) :
    ∃ A : Set Y, @MeasurableSet Y (borel Y) A ∧
      (∀ p x, x ∈ composant p → (p ∈ A ↔ x ∈ A)) ∧ X ∩ A = X ∩ U := by
  letI := TopologicalSpace.metrizableSpaceMetric Y
  borelize Y
  letI : MeasurableSpace (Y × Y) := borel (Y × Y)
  letI : BorelSpace (Y × Y) := ⟨rfl⟩
  let B : Set (Y × X) := {q | q.2.val ∈ U ∧ q.2.val ∈ composant q.1}
  letI : MeasurableSpace (Y × X) := borel (Y × X)
  letI : BorelSpace (Y × X) := ⟨rfl⟩
  let A : Set Y := Prod.fst '' B
  have hB : MeasurableSet B := by
    refine (hU.preimage (continuous_subtype_val.comp continuous_snd)).measurableSet.inter ?_
    exact hgraph.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).measurable
  have hi : InjOn Prod.fst B := by
    rintro ⟨p,x⟩ hx ⟨q,y⟩ hy (rfl : p = q)
    exact Prod.ext rfl (hunique p x y hx.2 hy.2)
  refine ⟨A, hB.image_of_continuousOn_injOn continuous_fst.continuousOn hi, ?_, ?_⟩
  · have move (p z : Y) (hz : z ∈ composant p) : p ∈ A → z ∈ A := by
      rintro ⟨⟨_,x⟩, hx, rfl⟩
      exact ⟨(z,x), ⟨hx.1, composant_trans hind (composant_swap hz) hx.2⟩, rfl⟩
    exact fun p z hz ↦ ⟨move p z hz, move z p (composant_swap hz)⟩
  · ext x
    constructor
    · rintro ⟨hxX, ⟨⟨p,y⟩, hy, rfl⟩⟩
      have he := hunique _ _ ⟨_,hxX⟩ hy.2 (composant_self _)
      exact ⟨hxX, Eq.mp (congrArg (fun z : Y ↦ z ∈ U) (congrArg Subtype.val he)) hy.1⟩
    · rintro ⟨hxX, hxU⟩
      exact ⟨hxX, ⟨(x,⟨x,hxX⟩), ⟨hxU,composant_self x⟩, rfl⟩⟩


namespace RelativeComponents

open Set TopologicalSpace OMA.S_mo_333725

lemma closed_component_graph (Z : Type*) [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] :
    IsClosed {p : Z × Z | p.2 ∈ connectedComponent p.1} := by
  let W (D : {D : Set Z // IsClopen D}) : Set (Z × Z) :=
    Prod.fst ⁻¹' (D.val)ᶜ ∪ Prod.snd ⁻¹' D.val
  have he : {p : Z × Z | p.2 ∈ connectedComponent p.1} = ⋂ D, W D := by
    ext p
    rw [mem_ofPred_eq, connectedComponent_eq_iInter_isClopen, mem_iInter, mem_iInter]
    constructor
    · intro hp D
      by_cases h : p.1 ∈ D.val
      · exact Or.inr (hp ⟨D.val,D.2,h⟩)
      · exact Or.inl h
    · intro hp D
      exact (hp ⟨D.val,D.2.1⟩).resolve_left (fun hn ↦ hn D.2.2)
  rw [he]
  exact isClosed_iInter fun D ↦
    ((D.2.compl.isClosed).preimage continuous_fst).union (D.2.isClosed.preimage continuous_snd)

lemma closed_relative_component_graph {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {F : Set Y} (hF : IsClosed F) :
    IsClosed {p : Y × Y | p.2 ∈ connectedComponentIn F p.1} := by
  letI : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  let lift (p : F × F) : Y × Y := (p.1, p.2)
  have he : {p : Y × Y | p.2 ∈ connectedComponentIn F p.1} =
      lift '' {q : F × F | q.2 ∈ connectedComponent q.1} := by
    ext ⟨x,y⟩
    constructor
    · intro h
      have hx : x ∈ F := (connectedComponentIn_nonempty_iff.mp ⟨y,h⟩)
      rw [mem_ofPred_eq, connectedComponentIn_eq_image hx] at h
      obtain ⟨z,hz,rfl⟩ := h
      exact ⟨(⟨x,hx⟩,z), hz,rfl⟩
    · rintro ⟨⟨u,v⟩, hv, he⟩
      apply Eq.mp (congrArg (fun p : Y × Y ↦ p.2 ∈ connectedComponentIn F p.1) he)
      change v.val ∈ connectedComponentIn F u.val
      rw [connectedComponentIn_eq_image u.2]
      exact ⟨v,hv,rfl⟩
  rw [he]
  exact ((closed_component_graph F).isCompact.image
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))).isClosed

end RelativeComponents

namespace ComposantCore
open Set Topology TopologicalSpace Filter
/-- A continuous map sending nonempty open sets to sets of second category
pulls ambient residual sets back to residual sets. -/
theorem preserves_residual {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : Z → Y} (hf : Continuous f)
    (him : ∀ O : Set Z, IsOpen O → O.Nonempty → ¬ IsMeagre (f '' O)) :
    Tendsto f (residual Z) (residual Y) := by
  apply le_countableGenerate_iff_of_countableInterFilter.mpr
  rintro D ⟨hD,hDd⟩
  apply residual_of_dense_open (hD.preimage hf)
  rw [dense_iff_inter_open]
  intro O hO hn
  by_contra hem
  apply him O hO hn
  have hm : IsMeagre Dᶜ := by simpa [IsMeagre] using residual_of_dense_open hD hDd
  apply hm.mono
  rintro y ⟨z,hz,rfl⟩ h
  exact hem ⟨z,hz,h⟩

end ComposantCore


namespace SmallContinuum
open Set Topology TopologicalSpace Metric

/-- Components of a compact Hausdorff space have a base of clopen
neighborhoods in the sense of the topology on subsets. -/
theorem clopen_inside {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {x : Z} {V : Set Z} (hV : IsOpen V) (h : connectedComponent x ⊆ V) :
    ∃ H : Set Z, IsClopen H ∧ x ∈ H ∧ H ⊆ V := by
  classical
  let I := {A : Set Z // IsClopen A ∧ x ∈ A}
  have hdis : Vᶜ ∩ ⋂ i : I, i.val = ∅ := by
    rw [← connectedComponent_eq_iInter_isClopen]
    exact eq_empty_iff_forall_notMem.mpr fun _ hz ↦ hz.1 (h hz.2)
  obtain ⟨s,hs⟩ := hV.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun i : I ↦ i.val) (fun i ↦ i.2.1.isClosed) hdis
  refine ⟨⋂ i ∈ s, (i : I).val, isClopen_biInter_finset fun i _ ↦ i.2.1,
    mem_iInter₂.mpr fun i _ ↦ i.2.2, ?_⟩
  intro z hz
  by_contra hn
  exact (eq_empty_iff_forall_notMem.mp hs z) ⟨hn,hz⟩

/-- Boundary bumping for a compact closed subset F: a component through an
interior point must meet the complement of every open set V contained in F. -/
theorem boundary_bumping {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [PreconnectedSpace Y] {F V : Set Y} (hF : IsClosed F) (hn : F ≠ univ)
    (hV : IsOpen V) (hVF : V ⊆ F) (x : F) :
    ∃ y ∈ connectedComponent x, y.val ∉ V := by
  classical
  letI : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  by_contra! ha
  obtain ⟨H,hH,hx,hHV⟩ := clopen_inside (hV.preimage continuous_subtype_val) ha
  let J := ((↑) : F → Y) '' H
  have hJc : IsClosed J := hF.isClosedMap_subtype_val _ hH.isClosed
  obtain ⟨A,hA,hAe⟩ := isOpen_induced_iff.mp hH.isOpen
  have hEq : J = A ∩ V := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      have hwA : w ∈ ((↑) : F → Y) ⁻¹' A := hAe ▸ hw
      exact ⟨hwA,hHV hw⟩
    · rintro ⟨hz,hzV⟩
      refine ⟨⟨z,hVF hzV⟩,?_,rfl⟩
      rw [← hAe]
      exact hz
  have hJo : IsOpen J := hEq ▸ hA.inter hV
  have hJu : J = univ := IsClopen.eq_univ ⟨hJc,hJo⟩ ⟨x.val,x,hx,rfl⟩
  apply hn
  apply eq_univ_of_forall
  intro w
  have hw : w ∈ J := hJu ▸ mem_univ w
  obtain ⟨v,_,rfl⟩ := hw
  exact v.2

/-- A proper open set with proper closure contains a nondegenerate
subcontinuum in any nondegenerate compact connected metric space. -/
theorem seed {Y : Type*} [MetricSpace Y] [CompactSpace Y] [ConnectedSpace Y] [Nontrivial Y] :
    ∃ O : Set Y, IsOpen O ∧ closure O ≠ univ ∧ ∃ K : Set Y, IsCompact K ∧ IsConnected K ∧ K ⊆ O ∧
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b := by
  obtain ⟨a,b,hab⟩ := exists_pair_ne Y
  let d := dist a b
  have hd : 0 < d := dist_pos.mpr hab
  let F := closedBall a (d / 4)
  let V := ball a (d / 4)
  let O := ball a (d / 2)
  have hV : a ∈ V := mem_ball_self (by linarith)
  have hF : a ∈ F := ball_subset_closedBall hV
  have hnF : F ≠ univ := by
    intro he
    have h : dist b a ≤ d / 4 := (he ▸ mem_univ b : b ∈ F)
    rw [dist_comm] at h
    linarith
  let x : F := ⟨a,hF⟩
  letI : CompactSpace F := isCompact_iff_compactSpace.mp isClosed_closedBall.isCompact
  obtain ⟨y,hy,hyV⟩ := boundary_bumping isClosed_closedBall hnF isOpen_ball ball_subset_closedBall x
  let K := ((↑) : F → Y) '' connectedComponent x
  refine ⟨O,isOpen_ball,?_,K,isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,?_,a,
    ⟨x,mem_connectedComponent,rfl⟩,y.val,⟨y,hy,rfl⟩,fun he ↦ hyV (he ▸ hV)⟩
  · intro h
    have hb : b ∈ closure O := h ▸ mem_univ b
    have hle : dist b a ≤ d / 2 := closure_ball_subset_closedBall hb
    rw [dist_comm] at hle
    linarith
  · rintro _ ⟨z,_,rfl⟩
    have hz : dist z.val a ≤ d / 4 := z.2
    exact lt_of_le_of_lt hz (by linarith)
end SmallContinuum

namespace ComposantKelley

open Set Topology TopologicalSpace Filter OMA.S_mo_333725

/-- Local consequence of Kelley's property: a proper continuum through x
that hits V inside O can be replaced by one through any nearby x' which
still hits V inside O. -/




lemma projections {Y : Type} [TopologicalSpace Y] [BaireSpace Y]
    (hm : (∀ (K : Set Y), IsSubcontinuum K → ∀ x ∈ K, ∀ O : Set Y, IsOpen O → K ⊆ O →
    ∀ V : Set Y, IsOpen V → (V ∩ K).Nonempty →
      ∃ W : Set Y, IsOpen W ∧ x ∈ W ∧ ∀ z ∈ W,
        ∃ L : Set Y, IsSubcontinuum L ∧ L ⊆ O ∧ z ∈ L ∧ (V ∩ L).Nonempty)) {O : Set Y} (ho : IsOpen O)
    (A : Set (Y × Y)) (ha : IsOpen A) (hn : (A ∩ ({p : Y × Y | ∃ K : Set Y, IsSubcontinuum K ∧ K ⊆ O ∧ p.1 ∈ K ∧ p.2 ∈ K})).Nonempty) :
    ¬ IsMeagre (Prod.fst '' (A ∩ ({p : Y × Y | ∃ K : Set Y, IsSubcontinuum K ∧ K ⊆ O ∧ p.1 ∈ K ∧ p.2 ∈ K}))) ∧ ¬ IsMeagre (Prod.snd '' (A ∩ ({p : Y × Y | ∃ K : Set Y, IsSubcontinuum K ∧ K ⊆ O ∧ p.1 ∈ K ∧ p.2 ∈ K}))) := by
  obtain ⟨⟨x,y⟩,ha', K,hK,hKO,hxK,hyK⟩ := hn
  obtain ⟨U,V,hU,hx,hV,hy,hsub⟩ := mem_nhds_prod_iff'.mp (ha.mem_nhds ha')
  obtain ⟨W,hW,hxW,hmove⟩ := hm K hK x hxK O ho hKO V hV ⟨y,hy,hyK⟩
  obtain ⟨T,hT,hyT,hback⟩ := hm K hK y hyK O ho hKO U hU ⟨x,hx,hxK⟩
  constructor
  · intro h
    apply not_isMeagre_of_isOpen (hU.inter hW) ⟨x,hx,hxW⟩ (h.mono ?_)
    rintro u ⟨hu,huW⟩
    obtain ⟨L,hL,hLO,huL,v,hv,hvL⟩ := hmove u huW
    exact ⟨(u,v), ⟨hsub ⟨hu,hv⟩,L,hL,hLO,huL,hvL⟩,rfl⟩
  · intro h
    apply not_isMeagre_of_isOpen (hV.inter hT) ⟨y,hy,hyT⟩ (h.mono ?_)
    rintro v ⟨hv,hvT⟩
    obtain ⟨L,hL,hLO,hvL,u,hu,huL⟩ := hback v hvT
    exact ⟨(u,v), ⟨hsub ⟨hu,hv⟩,L,hL,hLO,huL,hvL⟩,rfl⟩

/-- A dense Polish set contains two distinct points in one composant if
continua move locally and a proper open region contains a nondegenerate
subcontinuum with room to spare. -/
theorem of_local_movement {Y : Type} [TopologicalSpace Y] [MetrizableSpace Y]
    [CompactSpace Y] [Nontrivial Y] (hm : (∀ (K : Set Y), IsSubcontinuum K → ∀ x ∈ K, ∀ O : Set Y, IsOpen O → K ⊆ O →
    ∀ V : Set Y, IsOpen V → (V ∩ K).Nonempty →
      ∃ W : Set Y, IsOpen W ∧ x ∈ W ∧ ∀ z ∈ W,
        ∃ L : Set Y, IsSubcontinuum L ∧ L ⊆ O ∧ z ∈ L ∧ (V ∩ L).Nonempty))
    {O : Set Y} (ho : IsOpen O) (hproper : closure O ≠ univ)
    (hseed : ∃ a : Y × Y, a ∈ ({p : Y × Y | ∃ K : Set Y, IsSubcontinuum K ∧ K ⊆ O ∧ p.1 ∈ K ∧ p.2 ∈ K}) ∧ a.1 ≠ a.2)
    (X : Set Y) (hd : Dense X) [PolishSpace X] :
    ∃ p : Y, ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ x ∈ composant p ∧ y ∈ composant p := by
  classical
  letI := TopologicalSpace.metrizableSpaceMetric Y
  let F := closure (({p : Y × Y | ∃ K : Set Y, IsSubcontinuum K ∧ K ⊆ O ∧ p.1 ∈ K ∧ p.2 ∈ K}))
  letI : CompactSpace F := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have hR : F ⊆ {b : Y × Y | b.2 ∈ connectedComponentIn (closure O) b.1} := by
    refine closure_minimal ?_ (RelativeComponents.closed_relative_component_graph isClosed_closure)
    rintro b ⟨K,hK,hKO,hx,hy⟩
    exact hK.2.isPreconnected.subset_connectedComponentIn hx (hKO.trans subset_closure) hy
  have project (f : Y × Y → Y) (hcont : Continuous f)
      (hf : ∀ A : Set (Y × Y), IsOpen A → (A ∩ ({p : Y × Y | ∃ K : Set Y, IsSubcontinuum K ∧ K ⊆ O ∧ p.1 ∈ K ∧ p.2 ∈ K})).Nonempty →
        ¬ IsMeagre (f '' (A ∩ ({p : Y × Y | ∃ K : Set Y, IsSubcontinuum K ∧ K ⊆ O ∧ p.1 ∈ K ∧ p.2 ∈ K})))) :
      Tendsto (fun t : F ↦ f t.val) (residual F) (residual Y) := by
    refine ComposantCore.preserves_residual (hcont.comp continuous_subtype_val) ?_
    intro W hW hnW hcW
    obtain ⟨A,hA,rfl⟩ := isOpen_induced_iff.mp hW
    obtain ⟨z,hz⟩ := hnW
    have hh := mem_closure_iff.mp z.2 A hA hz
    apply hf A hA hh
    apply hcW.mono
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨⟨q,subset_closure hq.2⟩,hq.1,rfl⟩
  have hxF := project Prod.fst continuous_fst (fun A hA hn ↦ (projections hm ho A hA hn).1)
  have hyF := project Prod.snd continuous_snd (fun A hA hn ↦ (projections hm ho A hA hn).2)
  have hX := OMA.R_mo_333725_R1.residual_of_dense_polish X hd
  have hfste : ∀ᶠ z : F in residual F, z.val.1 ∈ X := hxF hX
  have hsnde : ∀ᶠ z : F in residual F, z.val.2 ∈ X := hyF hX
  have hxy := hfste.and hsnde
  obtain ⟨a,ha,haneq⟩ := hseed
  let N : Set F := {z | z.val.1 ≠ z.val.2}
  have hN : IsOpen N := isOpen_ne_fun (continuous_fst.comp continuous_subtype_val)
    (continuous_snd.comp continuous_subtype_val)
  obtain ⟨z,hnz,hzx,hzy⟩ := (dense_of_mem_residual hxy).inter_open_nonempty N hN
    ⟨⟨a,subset_closure ha⟩,haneq⟩
  let C := connectedComponentIn (closure O) z.val.1
  have hy : z.val.2 ∈ C := hR z.2
  have hx : z.val.1 ∈ closure O := connectedComponentIn_nonempty_iff.mp ⟨_,hy⟩
  have hC : IsSubcontinuum C := by
    refine ⟨?_, isConnected_connectedComponentIn_iff.mpr hx⟩
    letI : CompactSpace (closure O) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
    rw [show C = connectedComponentIn (closure O) z.val.1 from rfl, connectedComponentIn_eq_image hx]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hne : C ≠ univ := fun h ↦ hproper (eq_univ_of_univ_subset (h ▸ connectedComponentIn_subset _ _))
  exact ⟨z.val.1,z.val.1,hzx,z.val.2,hzy,hnz,OMA.R_mo_333725_R1.composant_self _,
    mem_sUnion.mpr ⟨C,⟨hC,hne,mem_connectedComponentIn hx⟩,hy⟩⟩

end ComposantKelley
namespace ComposantKelley
open Set Topology TopologicalSpace Filter OMA.S_mo_333725

/-- Kelley's property in the finite-open-set basis of the Vietoris topology. -/


theorem moves_of_kelley {Y : Type} [TopologicalSpace Y] (hk : (∀ K : Set Y, IsSubcontinuum K → ∀ x ∈ K, ∀ O : Set Y, IsOpen O → K ⊆ O →
    ∀ S : Finset (Set Y), (∀ V ∈ S, IsOpen V ∧ (V ∩ K).Nonempty) →
      ∃ W : Set Y, IsOpen W ∧ x ∈ W ∧ ∀ z ∈ W,
        ∃ L : Set Y, IsSubcontinuum L ∧ L ⊆ O ∧ z ∈ L ∧ ∀ V ∈ S, (V ∩ L).Nonempty)) :
    (∀ (K : Set Y), IsSubcontinuum K → ∀ x ∈ K, ∀ O : Set Y, IsOpen O → K ⊆ O →
    ∀ V : Set Y, IsOpen V → (V ∩ K).Nonempty →
      ∃ W : Set Y, IsOpen W ∧ x ∈ W ∧ ∀ z ∈ W,
        ∃ L : Set Y, IsSubcontinuum L ∧ L ⊆ O ∧ z ∈ L ∧ (V ∩ L).Nonempty) := by
  classical
  intro K hK x hx O hO hKO V hV hVK
  obtain ⟨W,hW,hxW,hL⟩ := hk K hK x hx O hO hKO {V} (by simpa using And.intro hV hVK)
  refine ⟨W,hW,hxW, ?_⟩
  intro z hz
  obtain ⟨L,hL,hLO,hzL,hM⟩ := hL z hz
  exact ⟨L,hL,hLO,hzL,hM V (Finset.mem_singleton_self _)⟩

theorem meets_composant_twice {Y : Type} [TopologicalSpace Y] [MetrizableSpace Y]
    [CompactSpace Y] [ConnectedSpace Y] [Nontrivial Y] (hm : (∀ (K : Set Y), IsSubcontinuum K → ∀ x ∈ K, ∀ O : Set Y, IsOpen O → K ⊆ O →
    ∀ V : Set Y, IsOpen V → (V ∩ K).Nonempty →
      ∃ W : Set Y, IsOpen W ∧ x ∈ W ∧ ∀ z ∈ W,
        ∃ L : Set Y, IsSubcontinuum L ∧ L ⊆ O ∧ z ∈ L ∧ (V ∩ L).Nonempty))
    (X : Set Y) (hd : Dense X) [PolishSpace X] :
    ∃ p : Y, ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ x ∈ composant p ∧ y ∈ composant p := by
  letI := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨O,hO,hbound,K,hKc,hKn,hKO,a,ha,b,hb,hab⟩ := SmallContinuum.seed (Y := Y)
  exact of_local_movement hm hO hbound ⟨(a,b),⟨K,⟨hKc,hKn⟩,hKO,ha,hb⟩,hab⟩ X hd

theorem kelley_case {Y : Type} [TopologicalSpace Y] [MetrizableSpace Y]
    [CompactSpace Y] [ConnectedSpace Y] [Nontrivial Y] (hk : (∀ K : Set Y, IsSubcontinuum K → ∀ x ∈ K, ∀ O : Set Y, IsOpen O → K ⊆ O →
    ∀ S : Finset (Set Y), (∀ V ∈ S, IsOpen V ∧ (V ∩ K).Nonempty) →
      ∃ W : Set Y, IsOpen W ∧ x ∈ W ∧ ∀ z ∈ W,
        ∃ L : Set Y, IsSubcontinuum L ∧ L ⊆ O ∧ z ∈ L ∧ ∀ V ∈ S, (V ∩ L).Nonempty))
    (X : Set Y) (hd : Dense X) [PolishSpace X] :
    ∃ p : Y, ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ x ∈ composant p ∧ y ∈ composant p :=
  meets_composant_twice (moves_of_kelley hk) X hd
end ComposantKelley

/-- The composant equivalence relation is a Borel subset of the square. -/
def H1 : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y] [CompactSpace Y]
    [ConnectedSpace Y] [Nontrivial Y], Indecomposable Y →
    @MeasurableSet (Y × Y) (borel (Y × Y)) {p | p.2 ∈ composant p.1}

/-- Remaining obstruction. In a continuum admitting two nonmeagre invariant
Borel pieces where local continuum movement also fails, find an ambient open set which does not agree with any
Borel union of composants outside a meagre set. -/
def H2 : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y] [CompactSpace Y]
    [ConnectedSpace Y] [Nontrivial Y], Indecomposable Y →
    ¬ (∀ (K : Set Y), IsSubcontinuum K → ∀ x ∈ K, ∀ O : Set Y, IsOpen O → K ⊆ O →
    ∀ V : Set Y, IsOpen V → (V ∩ K).Nonempty →
      ∃ W : Set Y, IsOpen W ∧ x ∈ W ∧ ∀ z ∈ W,
        ∃ L : Set Y, IsSubcontinuum L ∧ L ⊆ O ∧ z ∈ L ∧ (V ∩ L).Nonempty) →
    (∃ A : Set Y, @MeasurableSet Y (borel Y) A ∧ ¬ IsMeagre A ∧ ¬ IsMeagre Aᶜ ∧
      ∀ p x, x ∈ composant p → (p ∈ A ↔ x ∈ A)) →
    ∃ U : Set Y, IsOpen U ∧ ∀ A : Set Y, @MeasurableSet Y (borel Y) A →
      (∀ p x, x ∈ composant p → (p ∈ A ↔ x ∈ A)) → ¬ (A =ᵇ U)


theorem main : H1 → H2 → type_of% @OMA.S_mo_333725.main := by
  intro h1 h2 Y _ _ _ _ _ hind X hd hpol
  by_cases hm : (∀ (K : Set Y), IsSubcontinuum K → ∀ x ∈ K, ∀ O : Set Y, IsOpen O → K ⊆ O →
    ∀ V : Set Y, IsOpen V → (V ∩ K).Nonempty →
      ∃ W : Set Y, IsOpen W ∧ x ∈ W ∧ ∀ z ∈ W,
        ∃ L : Set Y, IsSubcontinuum L ∧ L ⊆ O ∧ z ∈ L ∧ (V ∩ L).Nonempty)
  · exact ComposantKelley.meets_composant_twice hm X hd
  by_contra h
  have hu (p : Y) (x y : X) (hx : x.val ∈ composant p) (hy : y.val ∈ composant p) : x = y := by
    apply Subtype.ext
    by_contra he
    exact h ⟨p, x, x.2, y, y.2, he, hx, hy⟩
  have lift := lift_trace hind X (h1 Y hind) hu
  obtain ⟨x,y,hxy⟩ := exists_pair_ne Y
  obtain ⟨U,V,hU,hV,hx,hy,hdj⟩ := t2_separation hxy
  obtain ⟨A,hA,hinv,heq⟩ := lift U hU
  have hN : ¬ IsMeagre A := fun hm ↦ nonmeagre_trace hd hU ⟨x,hx⟩
    (heq ▸ hm.mono (inter_subset_right : X ∩ A ⊆ A))
  have hC : ¬ IsMeagre Aᶜ := by
    intro hm
    apply nonmeagre_trace hd hV ⟨y,hy⟩ (hm.mono ?_)
    rintro z ⟨hzX,hzV⟩ hzA
    have hz : z ∈ X ∩ U := heq ▸ (show z ∈ X ∩ A from ⟨hzX,hzA⟩)
    exact Set.disjoint_left.mp hdj hz.2 hzV
  obtain ⟨W,hW,noLift⟩ := h2 Y hind hm ⟨A,hA,hN,hC,hinv⟩
  obtain ⟨D,hD,hI,he⟩ := lift W hW
  apply noLift D hD hI
  rw [Filter.eventuallyEq_set]
  filter_upwards [residual_of_dense_polish X hd] with z hz
  have hez := Set.ext_iff.mp he z
  exact ⟨fun h ↦ (hez.mp ⟨hz,h⟩).2, fun h ↦ (hez.mpr ⟨hz,h⟩).2⟩

end OMA.R_mo_333725_R1
