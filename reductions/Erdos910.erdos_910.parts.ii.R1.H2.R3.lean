import OMAReductions.R_Erdos910_erdos_910_parts_ii_R1
import Mathlib

/-! Reduction of the empty-interior step of Erdős Problem 910(ii).
A nontrivial indecomposable subcontinuum gives two disjoint dense composants.
Taking arbitrary subsets of one composant together with the other gives the cardinal bound.
The residual case has no compact subset of dimension greater than one. -/

-- Reduction Erdos910.erdos_910.parts.ii.R1.H2.R3 of step Erdos910.erdos_910.parts.ii.R1.H2
-- Credit: @pRizz

namespace OMA.R_Erdos910_erdos_910_parts_ii_R1_H2_R3

open Set
open scoped Cardinal

/-- Adjoining arbitrary subsets of `B` to a disjoint connected set dense on `B`
embeds the whole power set of `B` into the nontrivial connected subsets of `X`. -/
theorem powerset_connected_subsets {α : Type*} [TopologicalSpace α]
    {X A B : Set α} (hAX : A ⊆ X) (hBX : B ⊆ X) (hA : IsConnected A)
    (hAnt : A.Nontrivial) (hBcl : B ⊆ closure A) (hAB : Disjoint A B) :
    2 ^ Cardinal.mk B ≤ Cardinal.mk {Y : Set α | Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} := by
  rw [← Cardinal.mk_set]
  let Y : Set B → Set α := fun S => A ∪ Subtype.val '' S
  have image_mem (S : Set B) : Subtype.val '' S ⊆ B := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  let encode (S : Set B) : {Y : Set α | Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} :=
    ⟨Y S, union_subset hAX ((image_mem S).trans hBX),
      hA.subset_closure subset_union_left (union_subset subset_closure ((image_mem S).trans hBcl)),
      hAnt.mono subset_union_left⟩
  refine Cardinal.mk_le_of_injective (f := encode) ?_
  intro S T e
  have eq : Y S = Y T := congrArg Subtype.val e
  have recover (U : Set B) (x : B) : (x : α) ∈ Y U ↔ x ∈ U := by
    have nx : (x : α) ∉ A := fun hx => Set.disjoint_left.mp hAB hx x.property
    simp [Y, nx, Subtype.val_injective.eq_iff]
  ext x
  rw [← recover S, ← recover T, eq]

/-- The distance from a point in a nontrivial connected metric set takes all
values in some nondegenerate real interval. -/
theorem continuum_le_connected_card {α : Type} [MetricSpace α] {B : Set α}
    (hB : IsConnected B) (hBnt : B.Nontrivial) : 𝔠 ≤ Cardinal.mk B := by
  obtain ⟨a, ha, b, hb, hab⟩ := hBnt
  let f : α → ℝ := dist a
  have hfa : f a ∈ f '' B := mem_image_of_mem _ ha
  have hfb : f b ∈ f '' B := mem_image_of_mem _ hb
  have hpos : f a < f b := by
    simpa [f] using (dist_pos.mpr hab : 0 < dist a b)
  have hc : IsConnected (f '' B) := hB.image f (continuous_const.dist continuous_id).continuousOn
  have cover : Icc (f a) (f b) ⊆ f '' B :=
    (isPreconnected_iff_ordConnected.mp hc.isPreconnected).out hfa hfb
  have cards := Cardinal.mk_le_mk_of_subset cover
  rw [Cardinal.mk_Icc_real hpos] at cards
  have image_card : Cardinal.mk (f '' B) ≤ Cardinal.mk B := Cardinal.mk_image_le
  exact cards.trans image_card

/-- Two disjoint nontrivial connected sets suffice if one is dense on the other. -/
theorem continuum_power_of_two_connected {α : Type} [MetricSpace α] {X A B : Set α}
    (hAX : A ⊆ X) (hBX : B ⊆ X) (hA : IsConnected A) (hAnt : A.Nontrivial)
    (hB : IsConnected B) (hBnt : B.Nontrivial) (hBcl : B ⊆ closure A) (hAB : Disjoint A B) :
    2 ^ (𝔠 : Cardinal) ≤ Cardinal.mk {Y : Set α | Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} :=
  (Cardinal.power_le_power_left two_ne_zero (continuum_le_connected_card hB hBnt)).trans
    (powerset_connected_subsets hAX hBX hA hAnt hBcl hAB)

private theorem clopen_thickening {α : Type} [TopologicalSpace α] [CompactSpace α] [T2Space α]
    {x : α} {U : Set α} (hU : IsOpen U) (cover : connectedComponent x ⊆ U) :
    ∃ V : Set α, IsClopen V ∧ x ∈ V ∧ V ⊆ U := by
  classical
  let I := {s : Set α // IsClopen s ∧ x ∈ s}
  have hEmpty : Uᶜ ∩ (⋂ s : I, s.val) = ∅ := by
    rw [← connectedComponent_eq_iInter_isClopen x, ← disjoint_iff_inter_eq_empty,
      disjoint_compl_left_iff_subset]
    exact cover
  obtain ⟨fin, hfin⟩ := hU.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun s : I => s.val) (fun s => s.property.1.isClosed) hEmpty
  refine ⟨⋂ s ∈ fin, s.val, isClopen_biInter_finset fun s _ => s.property.1,
    mem_iInter₂.mpr fun s _ => s.property.2, ?_⟩
  rwa [← disjoint_compl_left_iff_subset, disjoint_iff_inter_eq_empty]

/-- Each component of a proper closed subset of a compact connected Hausdorff
space meets the frontier of that subset. -/
theorem closed_component_meets_frontier {α : Type} [TopologicalSpace α] [CompactSpace α]
    [T2Space α] [ConnectedSpace α] {F : Set α} (hF : IsClosed F) (hproper : F ≠ univ)
    (x : F) : ((Subtype.val '' connectedComponent x) ∩ frontier F).Nonempty := by
  classical
  let : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  by_contra hnone
  have hcover : connectedComponent x ⊆ Subtype.val ⁻¹' interior F := by
    intro y hy
    by_contra hyout
    exact hnone ⟨y, ⟨y, hy, rfl⟩, ⟨subset_closure y.property, hyout⟩⟩
  obtain ⟨V, hV, hxV, hVsub⟩ := clopen_thickening
    (isOpen_interior.preimage continuous_subtype_val) hcover
  let W : Set α := Subtype.val '' V
  have hWsub : W ⊆ interior F := by
    rintro _ ⟨z, hz, rfl⟩
    exact hVsub hz
  have closedW : IsClosed W := hF.isClosedMap_subtype_val _ hV.isClosed
  have openW : IsOpen W := by
    obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.mp hV.isOpen
    have interEq : W = U ∩ interior F := by
      apply Subset.antisymm
      · rintro _ ⟨y, hy, rfl⟩
        have hyU : y ∈ Subtype.val ⁻¹' U := by rwa [hUV]
        exact ⟨hyU, hVsub hy⟩
      · intro y hy
        let z : F := ⟨y, interior_subset hy.2⟩
        have hz : z ∈ V := by rw [← hUV]; exact hy.1
        exact ⟨z, hz, rfl⟩
    rw [interEq]
    exact hU.inter isOpen_interior
  have clopenW : IsClopen W := ⟨closedW, openW⟩
  rcases isClopen_iff.mp clopenW with hempty | hall
  · have hxW : (x : α) ∈ W := mem_image_of_mem _ hxV
    rw [hempty] at hxW
    exact hxW
  · exact hproper (eq_univ_of_univ_subset (hall ▸ hWsub.trans interior_subset))

private theorem connected_union_closed_side {α : Type} [TopologicalSpace α] [CompactSpace α]
    [T2Space α] [ConnectedSpace α] {K F : Set α} (hK : IsConnected K)
    (hF : IsClosed F) (hFproper : F ≠ univ) (front : frontier F ⊆ K)
    {V : Set F} (hV : IsClopen V) : IsConnected (K ∪ Subtype.val '' V) := by
  obtain ⟨p, hp⟩ := hK.nonempty
  refine ⟨⟨p, Or.inl hp⟩, isPreconnected_of_forall p ?_⟩
  rintro y (hy | ⟨z, hz, rfl⟩)
  · exact ⟨K, subset_union_left, hp, hy, hK.isPreconnected⟩
  · let D : Set α := Subtype.val '' connectedComponent z
    have Dside : D ⊆ Subtype.val '' V := image_mono (hV.connectedComponent_subset hz)
    obtain ⟨w, hwD, hwfront⟩ := closed_component_meets_frontier hF hFproper z
    have hd : IsConnected D :=
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    exact ⟨K ∪ D, union_subset_union_right K Dside, Or.inl hp,
      Or.inr (mem_image_of_mem _ mem_connectedComponent),
      (hK.union ⟨w, front hwfront, hwD⟩ hd).isPreconnected⟩

/-- A proper subcontinuum of an indecomposable compact connected space has empty interior. -/
theorem interior_proper_subcontinuum_eq_empty {α : Type} [TopologicalSpace α] [CompactSpace α]
    [T2Space α] [ConnectedSpace α] (indecomp : ∀ A B : Set α, IsCompact A → IsConnected A → IsCompact B → IsConnected B →
      A ≠ univ → B ≠ univ → A ∪ B ≠ univ)
    {K : Set α} (hK : IsCompact K) (hKc : IsConnected K) (proper : K ≠ univ) :
    interior K = ∅ := by
  classical
  by_contra hi
  obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hi
  let F := (interior K)ᶜ
  have hF : IsClosed F := isOpen_interior.isClosed_compl
  have hFproper : F ≠ univ := by
    intro eq
    exact (show v ∈ F from eq.symm ▸ mem_univ v) hv
  have front : frontier F ⊆ K := by
    change frontier (interior K)ᶜ ⊆ K
    rw [frontier_compl]
    exact frontier_subset_closure.trans (closure_minimal interior_subset hK.isClosed)
  obtain ⟨p, hp⟩ : Kᶜ.Nonempty := by simpa only [nonempty_compl] using proper
  let pF : F := ⟨p, fun h => hp (interior_subset h)⟩
  let : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  let D : Set α := Subtype.val '' connectedComponent pF
  have propD : D ≠ univ := by
    intro eq
    refine hFproper (eq_univ_of_univ_subset (eq ▸ ?_))
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  have compD : IsCompact D := isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have connD : IsConnected D :=
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have notCover := indecomp K D hK hKc compD connD proper propD
  obtain ⟨q, hq⟩ : (K ∪ D)ᶜ.Nonempty := by simpa only [nonempty_compl] using notCover
  let qF : F := ⟨q, fun h => hq (Or.inl (interior_subset h))⟩
  have qOutside : qF ∉ connectedComponent pF := fun h => hq (Or.inr (mem_image_of_mem _ h))
  rw [connectedComponent_eq_iInter_isClopen] at qOutside
  simp only [mem_iInter, not_forall] at qOutside
  obtain ⟨⟨V, hV, hpV⟩, hqV⟩ := qOutside
  let L := K ∪ Subtype.val '' V
  let R := K ∪ Subtype.val '' Vᶜ
  have propL : L ≠ univ := by
    intro eq
    rcases (show q ∈ L from eq.symm ▸ mem_univ q) with h | ⟨z, hz, ez⟩
    · exact hq (Or.inl h)
    · have eq : z = qF := Subtype.ext ez
      exact hqV (eq ▸ hz)
  have propR : R ≠ univ := by
    intro eq
    rcases (show p ∈ R from eq.symm ▸ mem_univ p) with h | ⟨z, hz, ez⟩
    · exact hp h
    · have eq : z = pF := Subtype.ext ez
      exact (eq ▸ hz : pF ∈ Vᶜ) hpV
  have cover : L ∪ R = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases hy : y ∈ K
    · exact Or.inl (Or.inl hy)
    · let z : F := ⟨y, fun h => hy (interior_subset h)⟩
      by_cases hz : z ∈ V
      · exact Or.inl (Or.inr (mem_image_of_mem _ hz))
      · exact Or.inr (Or.inr (mem_image_of_mem _ (show z ∈ Vᶜ from hz)))
  have compactL : IsCompact L := hK.union (hV.isClosed.isCompact.image continuous_subtype_val)
  have compactR : IsCompact R := hK.union (hV.compl.isClosed.isCompact.image continuous_subtype_val)
  exact indecomp L R compactL (connected_union_closed_side hKc hF hFproper front hV)
    compactR (connected_union_closed_side hKc hF hFproper front hV.compl) propL propR cover

/-- An indecomposable compact connected second-countable space contains two disjoint,
nontrivial connected sets with the first dense in the space. -/
private theorem two_dense_connected_sets {α : Type} [TopologicalSpace α] [CompactSpace α]
    [T2Space α] [ConnectedSpace α] [Nontrivial α] [SecondCountableTopology α]
    (indecomp : ∀ A B : Set α, IsCompact A → IsConnected A → IsCompact B → IsConnected B →
      A ≠ univ → B ≠ univ → A ∪ B ≠ univ) :
    ∃ A B : Set α, IsConnected A ∧ A.Nontrivial ∧ IsConnected B ∧ B.Nontrivial ∧
      Dense A ∧ Disjoint A B := by
  classical
  let composant (a : α) : Set α :=
    {x | ∃ K : Set α, IsCompact K ∧ IsConnected K ∧ K ≠ univ ∧ a ∈ K ∧ x ∈ K}
  have mem_composant (a : α) : a ∈ composant a := by
    obtain ⟨b, hb⟩ := exists_ne a
    refine ⟨{a}, isCompact_singleton, isConnected_singleton, ?_, by simp, by simp⟩
    intro e
    exact hb (by simpa only [mem_singleton_iff] using (e.symm ▸ mem_univ b : b ∈ ({a} : Set α)))
  have dense_composant (a : α) : Dense (composant a) := by
    intro y
    refine mem_closure_iff.mpr (fun U hU hy => ?_)
    by_cases ha : a ∈ U
    · exact ⟨a, ha, mem_composant a⟩
    obtain ⟨V, hV, hyV, hVU⟩ := normal_exists_closure_subset isClosed_singleton hU
      (singleton_subset_iff.mpr hy)
    have haF : a ∈ Vᶜ := fun hav => ha (hVU (subset_closure hav))
    have proper : Vᶜ ≠ univ := by
      intro heq
      exact (show y ∈ Vᶜ from heq.symm ▸ mem_univ y) (hyV (mem_singleton y))
    let : CompactSpace (Vᶜ : Set α) := isCompact_iff_compactSpace.mp hV.isClosed_compl.isCompact
    let x : (Vᶜ : Set α) := ⟨a, haF⟩
    let K : Set α := Subtype.val '' connectedComponent x
    obtain ⟨z, hzK, hzF⟩ := closed_component_meets_frontier hV.isClosed_compl proper x
    have hzU : z ∈ U := hVU (frontier_subset_closure (frontier_compl V ▸ hzF))
    have hKsub : K ⊆ Vᶜ := by
      rintro _ ⟨q, _, rfl⟩
      exact q.property
    refine ⟨z, hzU, K, isClosed_connectedComponent.isCompact.image continuous_subtype_val,
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
      ?_, ⟨x, mem_connectedComponent, rfl⟩, hzK⟩
    intro e
    exact proper (eq_univ_of_univ_subset (e ▸ hKsub))
  have isConnected_composant (a : α) : IsConnected (composant a) := by
    refine ⟨⟨a, mem_composant a⟩, isPreconnected_of_forall a ?_⟩
    rintro y ⟨K, hK, connected, proper, ha, hy⟩
    exact ⟨K, fun z hz => ⟨K, hK, connected, proper, ha, hz⟩, ha, hy, connected.isPreconnected⟩
  have disjoint_composants {a b : α} (separate : b ∉ composant a) :
      Disjoint (composant a) (composant b) := by
    refine Set.disjoint_left.mpr ?_
    rintro y ⟨A, hA, hAc, hAp, ha, hyA⟩ ⟨B, hB, hBc, hBp, hb, hyB⟩
    exact separate ⟨A ∪ B, hA.union hB, hAc.union ⟨y, hyA, hyB⟩ hBc,
      indecomp A B hA hAc hB hBc hAp hBp, Or.inl ha, Or.inr hb⟩
  have exists_outside_composant (a : α) : ∃ b, b ∉ composant a := by
    classical
    let I := {U : Set α // U ∈ TopologicalSpace.countableBasis α ∧ U.Nonempty ∧ a ∉ U}
    have : Countable I :=
      ((TopologicalSpace.countable_countableBasis α).mono fun _ h => h.1).to_subtype
    let F (i : I) := i.valᶜ
    let base (i : I) : F i := ⟨a, i.property.2.2⟩
    let D (i : I) : Set α := Subtype.val '' connectedComponent (base i)
    have closedD (i : I) : IsClosed (D i) := by
      have hFi : IsClosed (F i) :=
        (TopologicalSpace.isOpen_of_mem_countableBasis i.property.1).isClosed_compl
      exact hFi.isClosedMap_subtype_val _ isClosed_connectedComponent
    have connectedD (i : I) : IsConnected (D i) :=
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    have properD (i : I) : D i ≠ univ := by
      obtain ⟨p, hp⟩ := i.property.2.1
      intro eq
      obtain ⟨z, _, rfl⟩ := (show p ∈ D i from eq.symm ▸ mem_univ p)
      exact z.property hp
    have denseD (i : I) : Dense (D i)ᶜ := by
      rw [dense_iff_closure_eq, closure_compl,
        interior_proper_subcontinuum_eq_empty indecomp (closedD i).isCompact (connectedD i) (properD i),
        compl_empty]
    have allDense : Dense (⋂ i, (D i)ᶜ) :=
      dense_iInter_of_isOpen (fun i => (closedD i).isOpen_compl) denseD
    obtain ⟨b, hb⟩ := (dense_iff_inter_open.mp allDense) univ isOpen_univ ⟨a, mem_univ a⟩
    refine ⟨b, ?_⟩
    rintro ⟨K, hK, hKC, hKp, haK, hbK⟩
    obtain ⟨y, hy⟩ : Kᶜ.Nonempty := by simpa only [nonempty_compl] using hKp
    obtain ⟨U, hUB, hyU, disj⟩ :=
      (TopologicalSpace.isBasis_countableBasis α).exists_subset_of_mem_open hy hK.isClosed.isOpen_compl
    let i : I := ⟨U, hUB, ⟨y, hyU⟩, fun h => disj h haK⟩
    have cover : K ⊆ F i := fun _ hx hy' => disj hy' hx
    have hbD : b ∈ connectedComponentIn (F i) a :=
      hKC.isPreconnected.subset_connectedComponentIn haK cover hbK
    have hbD' : b ∈ D i := by
      change b ∈ Subtype.val '' connectedComponent (base i)
      rw [← connectedComponentIn_eq_image (base i).property]
      exact hbD
    exact (mem_iInter.mp hb.2 i) hbD'
  have nontrivial_composant (a : α) : (composant a).Nontrivial := by
    by_contra hn
    have ss := Set.not_nontrivial_iff.mp hn
    have sub : composant a ⊆ {a} := fun x hx => ss hx (mem_composant a)
    obtain ⟨b, hb⟩ := exists_ne a
    have hc : b ∈ closure (composant a) := dense_composant a b
    have h := closure_mono sub hc
    simp [hb] at h
  let p : α := Classical.choice inferInstance
  obtain ⟨q, hq⟩ := exists_outside_composant p
  exact ⟨composant p, composant q, isConnected_composant p, nontrivial_composant p,
    isConnected_composant q, nontrivial_composant q, dense_composant p, disjoint_composants hq⟩

/-- A nontrivial indecomposable compact subspace forces the full power-set lower bound. -/
private theorem continuum_power_of_indecomposable {α : Type} [MetricSpace α] [SecondCountableTopology α]
    {X K : Set α} (cover : K ⊆ X) (hK : IsCompact K) (connected : IsConnected K)
    (nontrivial : K.Nontrivial)
    (indecomp : ∀ A B : Set K, IsCompact A → IsConnected A → IsCompact B → IsConnected B →
      A ≠ univ → B ≠ univ → A ∪ B ≠ univ) :
    2 ^ (𝔠 : Cardinal) ≤ Cardinal.mk {Y : Set α | Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp connected
  let : Nontrivial K := nontrivial.coe_sort
  obtain ⟨S, T, hS, hSnt, hT, hTnt, denseS, disjointST⟩ := two_dense_connected_sets indecomp
  let A : Set α := Subtype.val '' S
  let B : Set α := Subtype.val '' T
  have image_sub (U : Set K) : Subtype.val '' U ⊆ X := by
    rintro _ ⟨x, _, rfl⟩
    exact cover x.property
  have near : B ⊆ closure A := by
    intro y hy
    apply image_closure_subset_closure_image continuous_subtype_val
    rw [denseS.closure_eq]
    exact image_mono (subset_univ _) hy
  have disjointAB : Disjoint A B := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, eq⟩
    have e : y = x := Subtype.val_injective eq
    exact Set.disjoint_left.mp disjointST hx (e ▸ hy)
  exact continuum_power_of_two_connected (image_sub _) (image_sub _)
    (hS.image _ continuous_subtype_val.continuousOn) (hSnt.image Subtype.val_injective)
    (hT.image _ continuous_subtype_val.continuousOn) (hTnt.image Subtype.val_injective) near disjointAB

/-- The classical compact case of the dimension step. Engelking's component
theorem followed by Bing's Theorem 5 supplies the indecomposable continuum. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))), IsCompact K →
    1 < smallInductiveDimension K →
    ∃ C : Set (EuclideanSpace ℝ (Fin n)), C ⊆ K ∧ IsCompact C ∧ IsConnected C ∧
      C.Nontrivial ∧
      (∀ A B : Set C, IsCompact A → IsConnected A → IsCompact B → IsConnected B →
        A ≠ univ → B ≠ univ → A ∪ B ≠ univ)

/-- The part with no compact subset of dimension greater than one. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X →
    1 < smallInductiveDimension X → ¬ (2 ≤ n ∧ (interior X).Nonempty) →
    (∀ K : Set (EuclideanSpace ℝ (Fin n)), K ⊆ X → IsCompact K →
      smallInductiveDimension K ≤ 1) →
    𝔠 < Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) |
      Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial}

theorem main : H1 → H2 → OMA.R_Erdos910_erdos_910_parts_ii_R1.H2 := by
  classical
  intro compactCase remainder n X connected dimX interiorGuard
  by_cases large : ∃ K : Set (EuclideanSpace ℝ (Fin n)), K ⊆ X ∧ IsCompact K ∧
      1 < smallInductiveDimension K
  · obtain ⟨K, cover, isCompactK, dimK⟩ := large
    obtain ⟨C, sub, isCompactC, connC, nontrivialC, indecomp⟩ := compactCase n K isCompactK dimK
    exact (Cardinal.cantor (𝔠 : Cardinal)).trans_le
      (continuum_power_of_indecomposable (sub.trans cover) isCompactC connC nontrivialC indecomp)
  · apply remainder n X connected dimX interiorGuard
    intro K cover isCompactK
    exact le_of_not_gt fun dimK => large ⟨K, cover, isCompactK, dimK⟩

end OMA.R_Erdos910_erdos_910_parts_ii_R1_H2_R3
