import OMAStatements.S_mo_413215
import Mathlib
-- Credit: @pankajarm

open Topology

namespace OMA.S_mo_413215

open Classical in
noncomputable def mk3 {X : Type*} (U V : Set X) : X → M :=
  fun p => if p ∈ U then M.u else if p ∈ V then M.v else M.x

theorem mk3_cont {X : Type*} [TopologicalSpace X] (U V : Set X) (hU : IsOpen U)
    (hV : IsOpen V) (hUV : Disjoint U V) : Continuous (mk3 U V) := by
  rw [continuous_generateFrom_iff]
  rintro s (rfl|rfl|rfl|rfl|rfl)
  · convert hU using 1; ext p; simp only [mk3, Set.mem_preimage, Set.mem_singleton_iff]
    split_ifs <;> simp_all
  · convert hV using 1; ext p; simp only [mk3, Set.mem_preimage, Set.mem_singleton_iff]
    have hd := Set.disjoint_left.1 hUV
    split_ifs <;> simp_all
  · convert hU using 1; ext p; simp only [mk3, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
    split_ifs <;> simp_all
  · convert hV using 1; ext p; simp only [mk3, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hd := Set.disjoint_left.1 hUV
    split_ifs <;> simp_all
  · convert isOpen_univ using 1; ext p; simp only [mk3, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
    split_ifs <;> simp_all

theorem mk3_collapse {X : Type*} (U V : Set X) : collapse ∘ mk3 U V = fun _ => Lambda.center := by
  funext p; simp only [Function.comp, mk3]; split_ifs <;> rfl

theorem isOpen_M_u : IsOpen ({M.u} : Set M) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (by simp)
theorem isOpen_M_au : IsOpen ({M.a, M.u} : Set M) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (by simp)
theorem isOpen_M_vb : IsOpen ({M.v, M.b} : Set M) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (by simp)

theorem lift_imp {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space A] [T2Space B] (i : A → B) (hi : Continuous i) (h : LiftProperty i collapse) :
    IsClosedEmbedding i := by
  have key : ∀ U V : Set A, IsOpen U → IsOpen V → Disjoint U V →
      ∃ lift : B → M, Continuous lift ∧ lift ∘ i = mk3 U V := by
    intro U V hU hV hUV
    obtain ⟨l, hl, hli, -⟩ := h (mk3 U V) (fun _ => Lambda.center) (mk3_cont U V hU hV hUV)
      continuous_const (by rw [mk3_collapse]; rfl)
    exact ⟨l, hl, hli⟩
  have hinj : Function.Injective i := by
    intro a1 a2 h12
    by_contra hne
    obtain ⟨U, V, hU, hV, h1, h2, hUV⟩ := t2_separation hne
    obtain ⟨l, -, hli⟩ := key U V hU hV hUV
    have e1 := congrFun hli a1
    have e2 := congrFun hli a2
    simp only [Function.comp, mk3, h1, if_true] at e1
    have : a2 ∉ U := fun h => Set.disjoint_left.1 hUV h h2
    simp only [Function.comp, mk3, this, h2, if_true, if_false] at e2
    rw [h12, e2] at e1
    cases e1
  have hind : IsInducing i := by
    constructor
    apply le_antisymm
    · exact continuous_iff_le_induced.1 hi
    · intro s hs
      obtain ⟨l, hl, hli⟩ := key s ∅ hs isOpen_empty (Set.disjoint_empty _)
      rw [isOpen_induced_iff]
      refine ⟨l ⁻¹' {M.u}, hl.isOpen_preimage _ isOpen_M_u, ?_⟩
      ext p
      have e := congrFun hli p
      simp only [Function.comp] at e
      simp only [Set.mem_preimage, Set.mem_singleton_iff, e, mk3]
      split_ifs <;> simp_all
  refine ⟨⟨hind, hinj⟩, ?_⟩
  apply isClosed_of_closure_subset
  intro y hy
  by_contra hny
  classical
  let bottom : B → Lambda := fun z => if z = y then Lambda.a else Lambda.center
  have hb : Continuous bottom := by
    rw [continuous_generateFrom_iff]
    rintro s (rfl|rfl|rfl)
    · convert (isOpen_compl_singleton (x := y)) using 1; ext z
      simp only [bottom, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff]
      split_ifs <;> simp_all
    · convert isOpen_univ using 1; ext z
      simp only [bottom, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
      split_ifs <;> simp_all
    · convert (isOpen_compl_singleton (x := y)) using 1; ext z
      simp only [bottom, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_compl_iff]
      split_ifs <;> simp_all
  have hcomm : collapse ∘ (fun _ : A => M.x) = bottom ∘ i := by
    funext p
    have : i p ≠ y := fun h => hny ⟨p, h⟩
    simp [bottom, this, collapse]
  obtain ⟨l, hl, hli, hlb⟩ := h _ bottom continuous_const hb hcomm
  have hly : l y = M.a := by
    have e := congrFun hlb y
    simp only [Function.comp, bottom, if_true] at e
    revert e; cases l y <;> simp [collapse]
  have hW : IsOpen (l ⁻¹' {M.a, M.u}) := hl.isOpen_preimage _ isOpen_M_au
  obtain ⟨z, hz, ⟨p, rfl⟩⟩ := mem_closure_iff.1 hy _ hW (by simp [hly])
  have e := congrFun hli p
  simp only [Function.comp] at e
  simp [e] at hz


theorem isOpen_L_c : IsOpen ({Lambda.center} : Set Lambda) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (by simp)
theorem isClosed_L_a : IsClosed ({Lambda.a} : Set Lambda) := by
  rw [← isOpen_compl_iff]
  have e : ({Lambda.a} : Set Lambda)ᶜ = {Lambda.b, Lambda.center} := by
    ext t; cases t <;> simp
  rw [e]
  exact (TopologicalSpace.isOpen_generateFrom_of_mem (show ({Lambda.b, Lambda.center} : Set Lambda) ∈
    ({({Lambda.center} : Set Lambda), {Lambda.a, Lambda.center}, {Lambda.b, Lambda.center}} : Set (Set Lambda)) by simp))
theorem isClosed_L_b : IsClosed ({Lambda.b} : Set Lambda) := by
  rw [← isOpen_compl_iff]
  have e : ({Lambda.b} : Set Lambda)ᶜ = {Lambda.a, Lambda.center} := by
    ext t; cases t <;> simp
  rw [e]
  exact (TopologicalSpace.isOpen_generateFrom_of_mem (show ({Lambda.a, Lambda.center} : Set Lambda) ∈
    ({({Lambda.center} : Set Lambda), {Lambda.a, Lambda.center}, {Lambda.b, Lambda.center}} : Set (Set Lambda)) by simp))
theorem isClosed_M_aux : IsClosed ({M.a, M.u, M.x} : Set M) := by
  rw [← isOpen_compl_iff]
  convert isOpen_M_vb using 1
  ext t; cases t <;> simp
theorem isClosed_M_xvb : IsClosed ({M.x, M.v, M.b} : Set M) := by
  rw [← isOpen_compl_iff]
  convert isOpen_M_au using 1
  ext t; cases t <;> simp
theorem isOpen_M_v : IsOpen ({M.v} : Set M) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (by simp)
theorem isOpen_M_uxv : IsOpen ({M.u, M.x, M.v} : Set M) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (by simp)

open Classical in
noncomputable def liftf {B : Type} (bottom : B → Lambda) (U' V' : Set B) : B → M :=
  fun z => if bottom z = Lambda.a then M.a else if bottom z = Lambda.b
    then M.b else if z ∈ U' then M.u else if z ∈ V' then M.v else M.x

theorem liftf_coll {B : Type} (bottom : B → Lambda) (U' V' : Set B) :
    collapse ∘ liftf bottom U' V' = bottom := by
  funext z
  simp only [Function.comp, liftf]
  rcases h : bottom z with _|_|_ <;> simp [collapse] <;> split_ifs <;> rfl

theorem liftf_cont {B : Type} [TopologicalSpace B] (bottom : B → Lambda) (hbot : Continuous bottom)
    (U' V' : Set B) (hU'o : IsOpen U') (hV'o : IsOpen V') (hU'V' : ∀ z, z ∈ U' → z ∉ V')
    (hU'b : ∀ z, z ∈ U' → bottom z ≠ Lambda.b) (hV'a : ∀ z, z ∈ V' → bottom z ≠ Lambda.a)
    (hBaU : ∀ z, bottom z = Lambda.a → z ∈ U') (hBbV : ∀ z, bottom z = Lambda.b → z ∈ V') :
    Continuous (liftf bottom U' V') := by
  have hBac : IsClosed (bottom ⁻¹' {Lambda.a}) := isClosed_L_a.preimage hbot
  have hBbc : IsClosed (bottom ⁻¹' {Lambda.b}) := isClosed_L_b.preimage hbot
  rw [continuous_generateFrom_iff]
  rintro s (rfl|rfl|rfl|rfl|rfl)
  · convert hU'o.inter hBac.isOpen_compl using 1
    ext z; have := hU'b z; have := hU'V' z
    simp only [liftf, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
      Set.mem_compl_iff]
    split_ifs <;> simp_all
  · convert hV'o.inter hBbc.isOpen_compl using 1
    ext z; have := hV'a z; have := hU'V' z
    simp only [liftf, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
      Set.mem_compl_iff]
    split_ifs <;> simp_all
  · convert hU'o using 1
    ext z; have := hU'b z; have := hBaU z
    simp only [liftf, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
    split_ifs <;> simp_all
  · convert hV'o using 1
    ext z; have := hV'a z; have := hBbV z; have := hU'V' z
    simp only [liftf, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
    split_ifs <;> simp_all
  · convert isOpen_L_c.preimage hbot using 1
    ext z
    simp only [liftf, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases h : bottom z with _|_|_ <;> simp <;> split_ifs <;> simp_all

theorem imp_lift {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [CompletelyNormalSpace B] (i : A → B) (hi : IsClosedEmbedding i) :
    LiftProperty i collapse := by
  classical
  intro top bottom htop hbot hcomm
  have hc : ∀ p, collapse (top p) = bottom (i p) := fun p => congrFun hcomm p
  set Ba := bottom ⁻¹' {Lambda.a} with hBa
  set Bb := bottom ⁻¹' {Lambda.b} with hBb
  have hBac : IsClosed Ba := isClosed_L_a.preimage hbot
  have hBbc : IsClosed Bb := isClosed_L_b.preimage hbot
  set S1 := Ba ∪ i '' (top ⁻¹' {M.u}) with hS1
  set S2 := Bb ∪ i '' (top ⁻¹' {M.v}) with hS2
  set K1 := Ba ∪ i '' (top ⁻¹' {M.a, M.u, M.x}) with hK1
  set K2 := Bb ∪ i '' (top ⁻¹' {M.x, M.v, M.b}) with hK2
  have hK1c : IsClosed K1 := hBac.union (hi.isClosedMap _ (isClosed_M_aux.preimage htop))
  have hK2c : IsClosed K2 := hBbc.union (hi.isClosedMap _ (isClosed_M_xvb.preimage htop))
  have hS1K : S1 ⊆ K1 := Set.union_subset_union_right _ (Set.image_mono (by
    intro p hp; simp_all))
  have hS2K : S2 ⊆ K2 := Set.union_subset_union_right _ (Set.image_mono (by
    intro p hp; simp_all))
  have d1 : Disjoint K1 S2 := by
    rw [Set.disjoint_left]
    rintro z (hz|⟨p, hp, rfl⟩) (hz'|⟨q, hq, hq'⟩)
    · simp_all
    · have := hc q; simp_all [collapse]
    · have := hc p; simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with h|h|h <;> simp_all [collapse]
    · have := hi.injective hq'; subst this; simp_all
  have d2 : Disjoint S1 K2 := by
    rw [Set.disjoint_left]
    rintro z (hz|⟨q, hq, rfl⟩) (hz'|⟨p, hp, hp'⟩)
    · simp_all
    · have := hc p; simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rw [← hp'] at hz; rcases hp with h|h|h <;> simp_all [collapse]
    · have := hc q; simp_all [collapse]
    · have := hi.injective hp'; subst this; simp_all
  have hsep : SeparatedNhds S1 S2 := separatedNhds_iff_disjoint.2 (completely_normal
    (Disjoint.mono_left (closure_minimal hS1K hK1c) d1)
    (Disjoint.mono_right (closure_minimal hS2K hK2c) d2))
  obtain ⟨U3, V3, hU3, hV3, hSU, hSV, hUV⟩ := hsep
  obtain ⟨W1, hW1, hW1e⟩ := hi.isInducing.isOpen_iff.1 (isOpen_M_au.preimage htop)
  obtain ⟨W2, hW2, hW2e⟩ := hi.isInducing.isOpen_iff.1 (isOpen_M_vb.preimage htop)
  set U' := U3 ∩ (Set.range i \ W1)ᶜ ∩ Bbᶜ with hU'
  set V' := V3 ∩ (Set.range i \ W2)ᶜ ∩ Baᶜ with hV'
  have hU'o : IsOpen U' := (hU3.inter (hi.isClosed_range.sdiff hW1).isOpen_compl).inter
    hBbc.isOpen_compl
  have hV'o : IsOpen V' := (hV3.inter (hi.isClosed_range.sdiff hW2).isOpen_compl).inter
    hBac.isOpen_compl
  have hU'V' : ∀ z, z ∈ U' → z ∉ V' := fun z h1 h2 =>
    Set.disjoint_left.1 hUV h1.1.1 h2.1.1
  have hU'b : ∀ z, z ∈ U' → bottom z ≠ Lambda.b := fun z h => h.2
  have hV'a : ∀ z, z ∈ V' → bottom z ≠ Lambda.a := fun z h => h.2
  have hBaU : ∀ z, bottom z = Lambda.a → z ∈ U' := by
    intro z hz
    refine ⟨⟨hSU (Or.inl hz), ?_⟩, by simp [hBb, hz]⟩
    rintro ⟨⟨p, rfl⟩, hn⟩
    apply hn
    have : p ∈ i ⁻¹' W1 := by
      rw [hW1e]; have := hc p; rw [hz] at this; revert this
      simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
      cases top p <;> simp [collapse]
    exact this
  have hBbV : ∀ z, bottom z = Lambda.b → z ∈ V' := by
    intro z hz
    refine ⟨⟨hSV (Or.inl hz), ?_⟩, by simp [hBa, hz]⟩
    rintro ⟨⟨p, rfl⟩, hn⟩
    apply hn
    have : p ∈ i ⁻¹' W2 := by
      rw [hW2e]; have := hc p; rw [hz] at this; revert this
      simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
      cases top p <;> simp [collapse]
    exact this
  refine ⟨liftf bottom U' V', liftf_cont bottom hbot U' V' hU'o hV'o hU'V' hU'b hV'a hBaU hBbV,
    ?_, liftf_coll bottom U' V'⟩
  clear_value U' V'
  funext p
  have h := hc p
  have e1 : i p ∈ W1 ↔ top p ∈ ({M.a, M.u} : Set M) := by
    rw [← Set.mem_preimage, hW1e]; rfl
  have e2 : i p ∈ W2 ↔ top p ∈ ({M.v, M.b} : Set M) := by
    rw [← Set.mem_preimage, hW2e]; rfl
  have r : i p ∈ Set.range i := ⟨p, rfl⟩
  have hu : top p = M.u → i p ∈ U3 := fun hh => hSU (Or.inr ⟨p, hh, rfl⟩)
  have hv : top p = M.v → i p ∈ V3 := fun hh => hSV (Or.inr ⟨p, hh, rfl⟩)
  have iU : i p ∈ U' ↔ i p ∈ U3 ∧ top p ∈ ({M.a, M.u} : Set M) ∧ bottom (i p) ≠ Lambda.b := by
    rw [hU']; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff, r, true_and,
      not_not, e1, hBb, Set.mem_preimage, Set.mem_singleton_iff, and_assoc]
  have iV : i p ∈ V' ↔ i p ∈ V3 ∧ top p ∈ ({M.v, M.b} : Set M) ∧ bottom (i p) ≠ Lambda.a := by
    rw [hV']; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff, r, true_and,
      not_not, e2, hBa, Set.mem_preimage, Set.mem_singleton_iff, and_assoc]
  clear_value Ba Bb S1 S2 K1 K2
  clear d1 d2 hS1K hS2K hK1c hK2c hSU hSV
  simp only [Function.comp, liftf]
  rcases ht : top p with _|_|_|_|_
  · rw [ht] at h; simp [collapse] at h; simp [← h]
  · rw [ht] at h; simp [collapse] at h
    have : i p ∈ U' := iU.2 ⟨hu ht, by simp [ht], by rw [← h]; simp⟩
    simp [← h, this]
  · rw [ht] at h; simp [collapse] at h
    have h1 : i p ∉ U' := fun hh => by have := (iU.1 hh).2.1; simp [ht] at this
    have h2 : i p ∉ V' := fun hh => by have := (iV.1 hh).2.1; simp [ht] at this
    simp [← h, h1, h2]
  · rw [ht] at h; simp [collapse] at h
    have h1 : i p ∉ U' := fun hh => by have := (iU.1 hh).2.1; simp [ht] at this
    have : i p ∈ V' := iV.2 ⟨hv ht, by simp [ht], by rw [← h]; simp⟩
    simp [← h, h1, this]
  · rw [ht] at h; simp [collapse] at h; simp [← h]



instance twoPointDiscrete : DiscreteTopology TwoPoint := ⟨rfl⟩

theorem final_part : ¬ LiftProperty endInclusion projection := by
  classical
  intro h
  let top : ↥({0, 1} : Set ℝ) → TwoPoint := fun z => if (z : ℝ) = 0 then TwoPoint.zero else TwoPoint.one
  have hd : DiscreteTopology ↥({0, 1} : Set ℝ) := inferInstance
  obtain ⟨l, hl, hli, -⟩ := h top (fun _ => ()) continuous_of_discreteTopology continuous_const rfl
  have e := PreconnectedSpace.constant inferInstance hl (x := (0 : ℝ)) (y := 1)
  have e0 := congrFun hli ⟨0, by simp⟩
  have e1 := congrFun hli ⟨1, by simp⟩
  simp only [Function.comp, endInclusion, top] at e0 e1
  rw [e0, e1] at e
  simp at e

theorem solution' : type_of% @OMA.S_mo_413215.main := by
  refine ⟨?_, ?_, ?_, final_part⟩
  · rw [continuous_generateFrom_iff]
    rintro s (rfl|rfl|rfl)
    · convert isOpen_M_uxv using 1; ext t; cases t <;> simp [collapse]
    · convert isOpen_M_au.union isOpen_M_uxv using 1; ext t; cases t <;> simp [collapse]
    · convert isOpen_M_vb.union isOpen_M_uxv using 1; ext t; cases t <;> simp [collapse]
  · intro A B _ _ _ _ _ i hi
    exact ⟨lift_imp i hi, imp_lift i⟩
  · apply imp_lift
    exact (Set.toFinite _).isClosed.isClosedEmbedding_subtypeVal

end OMA.S_mo_413215

theorem OMA.solution : type_of% @OMA.S_mo_413215.main := OMA.S_mo_413215.solution'
