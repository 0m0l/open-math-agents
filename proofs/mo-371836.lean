import OMAStatements.S_mo_371836

open OMA.S_mo_371836
open Set Topology Filter

private theorem bool_eq {Y : Type} [TopologicalSpace Y] {f g : C(Y, Bool)}
    (h : f.Homotopic g) (y : Y) : f y = g y := by
  obtain ⟨H⟩ := h
  have hc : Continuous (fun t : unitInterval => H (t, y)) :=
    H.continuous.comp (continuous_id.prodMk continuous_const)
  simpa using PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
    hc (x := 0) (y := 1)

private theorem hom_of_eq {Y : Type} [TopologicalSpace Y] {f g : C(Y, Bool)}
    (h : ∀ y, f y = g y) : f.Homotopic g := by
  rw [ContinuousMap.ext h]

open Metric in
private theorem cwLocal {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] : LocallyConnectedSpace X := by
  refine locallyConnectedSpace_iff_connectedComponentIn_open.mpr ?_
  intro U hU x _
  apply isClosed_compl_iff.mp
  apply (CWComplex.closed univ _ (subset_univ _)).mpr
  intro n i
  let f : (Fin n → ℝ) → X := RelCWComplex.map n i
  let D : Set (Fin n → ℝ) := closedBall 0 1
  let K := connectedComponentIn U x
  have hf : ContinuousOn f D := RelCWComplex.continuousOn n i
  change IsClosed (Kᶜ ∩ f '' D)
  rw [← image_preimage_inter]
  have hD : IsCompact D := isCompact_closedBall _ _
  have hc : IsClosed (f ⁻¹' Kᶜ ∩ D) := by
    apply isClosed_of_closure_subset
    intro y hy
    have yd : y ∈ D := closure_minimal inter_subset_right hD.isClosed hy
    refine ⟨?_, yd⟩
    change f y ∉ connectedComponentIn U x
    intro hfy
    have hu := connectedComponentIn_subset U x hfy
    obtain ⟨r, hr, hs⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hf y yd).preimage_mem_nhdsWithin (hU.mem_nhds hu))
    have hconv : Convex ℝ (ball y r ∩ D) :=
      (convex_ball y r).inter (convex_closedBall _ _)
    have hp := hconv.isPreconnected.image f (hf.mono inter_subset_right)
    have hsub := hp.subset_connectedComponentIn
      (mem_image_of_mem f (show y ∈ ball y r ∩ D from ⟨mem_ball_self hr, yd⟩))
      (image_subset_iff.mpr hs)
    obtain ⟨z, hz, hn, hd⟩ := mem_closure_iff.mp hy _ isOpen_ball (mem_ball_self hr)
    apply hn
    change f z ∈ connectedComponentIn U x
    rw [connectedComponentIn_eq hfy]
    exact hsub (mem_image_of_mem _ ⟨hz, hd⟩)
  exact ((hD.of_isClosed_subset hc inter_subset_right).image_of_continuousOn
    (hf.mono inter_subset_right)).isClosed

variable {X : Type} [s : TopologicalSpace X] {A : Set X} {x : X}

private theorem refineProfile (h : Profile A) (V : Set X) (hv : IsOpen V) (ha : A ⊆ V) :
    ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧ U ⊆ V ∧ IsPreconnected U := by
  obtain ⟨U, ho, hu, hsub, ht⟩ := h V hv ha
  refine ⟨U, ho, hu, hsub, isPreconnected_iff_preconnectedSpace.mpr ?_⟩
  apply preconnectedSpace_of_forall_constant
  intro f hf a b
  obtain ⟨c, hc⟩ := ht ⟨f, hf⟩
  exact (bool_eq hc a).trans (bool_eq hc b).symm

private theorem prof [LocallyConnectedSpace X] (h : IsConnected A) : Profile A := by
  intro V hv ha
  obtain ⟨a, ha'⟩ := h.nonempty
  let U := connectedComponentIn V a
  refine ⟨U, hv.connectedComponentIn, h.isPreconnected.subset_connectedComponentIn ha' ha,
    connectedComponentIn_subset _ _, ?_⟩
  have hc : PreconnectedSpace U :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  intro f
  let z : U := ⟨a, mem_connectedComponentIn (ha ha')⟩
  exact ⟨f z, hom_of_eq fun y => hc.constant f.continuous (x := y) (y := z)⟩

private theorem localOfProfile (h : ∀ a : X, Profile ({a} : Set X)) :
    LocallyConnectedSpace X := by
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro a V hv
  obtain ⟨W, hw, ho, ha⟩ := mem_nhds_iff.mp hv
  obtain ⟨U, hu, hs, ht, hc⟩ := refineProfile (h a) W ho (singleton_subset_iff.mpr ha)
  exact ⟨U, ht.trans hw, hu, hs rfl, ⟨⟨a, hs rfl⟩, hc⟩⟩

private theorem enlarge [LocallyConnectedSpace X] (h : Profile A) (hx : x ∈ closure A) :
    Profile (insert x A) := by
  intro V hv hs
  obtain ⟨U, hu, ha, huv, hc⟩ := refineProfile h V hv ((subset_insert x A).trans hs)
  let W := connectedComponentIn V x
  have hw : IsOpen W := hv.connectedComponentIn
  have hxw : x ∈ W := mem_connectedComponentIn (hs (mem_insert _ _))
  obtain ⟨z, hz, hza⟩ := mem_closure_iff.mp hx W hw hxw
  have hconn : IsConnected (U ∪ W) :=
    ⟨⟨z, Or.inr hz⟩, hc.union' ⟨z, ha hza, hz⟩ isPreconnected_connectedComponentIn⟩
  obtain ⟨D, hd, hd', hdv, ht⟩ := prof hconn V hv
    (union_subset huv (connectedComponentIn_subset _ _))
  have hi : insert x A ⊆ U ∪ W := insert_subset (Or.inr hxw) (ha.trans subset_union_left)
  exact ⟨D, hd, hi.trans hd', hdv, ht⟩

private theorem detect [NormalSpace X] [T1Space X] (ha : A.Nonempty) (hc : IsClosed A)
    (h : Profile (insert x A)) : x ∈ A := by
  by_contra hx
  obtain ⟨V, D, hv, hd, hav, hxd, hdis⟩ :=
    normal_separation hc isClosed_singleton (disjoint_singleton_right.mpr hx)
  obtain ⟨U, _, hs, hu, hp⟩ := refineProfile h _ (hv.union hd)
    (insert_subset (Or.inr (hxd rfl)) (hav.trans subset_union_left))
  obtain ⟨a, ha'⟩ := ha
  have hsub := hp.subset_left_of_subset_union hv hd hdis hu
    ⟨a, hs (mem_insert_of_mem _ ha'), hav ha'⟩
  exact disjoint_left.mp hdis (hsub (hs (mem_insert _ _))) (hxd rfl)

-- Separate a closed set from an outside point by finitely many closed connected sets.
private theorem cover [CompactSpace X] [T2Space X] [LocallyConnectedSpace X]
    (hc : IsClosed A) (hx : x ∉ A) :
    ∃ (U : A → Set X) (I : Finset A), A ⊆ ⋃ i ∈ I, U i ∧
      ∀ i, IsClosed (U i) ∧ IsConnected (U i) ∧ x ∉ U i := by
  have aux : ∀ a : A, ∃ V : Set X, IsOpen V ∧ a.val ∈ V ∧ IsConnected V ∧ x ∉ closure V := by
    intro a
    have hn : a.val ∈ ({x} : Set X)ᶜ := fun e => hx ((show a.val = x from e) ▸ a.property)
    obtain ⟨W, hw, ha, hs, _⟩ := exists_open_between_and_isCompact_closure
      isCompact_singleton isClosed_singleton.isOpen_compl (singleton_subset_iff.mpr hn)
    have hm := ha (mem_singleton a.val)
    exact ⟨connectedComponentIn W a.val, hw.connectedComponentIn,
      mem_connectedComponentIn hm, isConnected_connectedComponentIn_iff.mpr hm,
      fun he => hs (closure_mono (connectedComponentIn_subset _ _) he) rfl⟩
  choose V ho ha hconn hn using aux
  obtain ⟨I, hi⟩ := hc.isCompact.elim_finite_subcover V ho
    (fun a h => mem_iUnion.mpr ⟨⟨a, h⟩, ha _⟩)
  exact ⟨fun i => closure (V i), I, hi.trans (iUnion₂_mono fun _ _ => subset_closure),
    fun i => ⟨isClosed_closure, (hconn i).closure, hn i⟩⟩

private theorem transfer [CompactSpace X] [T2Space X] [LocallyConnectedSpace X]
    (r : TopologicalSpace X) (h : ∀ B : Set X, @Profile X r B ↔ @Profile X s B) :
    Continuous[r, s] (@id X) := by
  let _ : TopologicalSpace X := s
  have lr : @LocallyConnectedSpace X r :=
    @localOfProfile X r fun a => (h _).mpr (prof isConnected_singleton)
  have closed : ∀ B : Set X, IsClosed B → IsConnected B → @IsClosed X r B := by
    intro B hb hc
    apply @isClosed_of_closure_subset X r B
    intro y hy
    exact detect hc.nonempty hb ((h _).mp
      (@enlarge X r B y lr ((h B).mpr (prof hc)) hy))
  apply (@continuous_iff_isClosed X X r s id).mpr
  intro F hf
  change @IsClosed X r F
  apply @isClosed_of_closure_subset X r F
  intro y hy
  by_contra hn
  obtain ⟨U, I, hu, hh⟩ := cover hf hn
  have hI : @IsClosed X r (⋃ i ∈ I, U i) := by
    let _ : TopologicalSpace X := r
    exact isClosed_biUnion_finset fun i _ => closed _ (hh i).1 (hh i).2.1
  obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp (@closure_minimal X r _ _ hu hI y hy)
  exact (hh i).2.2 hi

theorem OMA.solution : type_of% @OMA.S_mo_371836.main := by
  intro Y r hc hm
  constructor
  · exact fun h => ⟨r, hc, inferInstance, h, fun _ => Iff.rfl⟩
  rintro ⟨t, ht, h₂, ⟨cw⟩, test⟩
  have cont := @transfer Y t ht h₂ (@cwLocal Y t h₂ cw) r test
  have rev : Continuous[t, r] (@id Y) := by
    apply (@continuous_iff_isClosed Y Y t r id).mpr
    intro F hF
    have h := @Continuous.isClosedMap Y Y r t hc h₂ id cont F hF
    rw [image_id] at h
    exact h
  have eq : r = t := le_antisymm (continuous_id_iff_le.mp cont) (continuous_id_iff_le.mp rev)
  subst t
  exact ⟨cw⟩
