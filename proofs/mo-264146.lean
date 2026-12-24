import OMAStatements.S_mo_264146

open OMA.S_mo_264146
open Set Filter Topology

namespace OMA.P_mo_264146

theorem loc_symm {X : Type} [TopologicalSpace X] {x y : X}
    (h : LocEq x y) : LocEq y x := by
  obtain ⟨U,V,hU,hV,hx,hy,e,he⟩ := h
  refine ⟨V,U,hV,hU,hy,hx,e.symm,?_⟩
  have hsub : e ⟨x,hx⟩ = ⟨y,hy⟩ := Subtype.ext he
  rw [← hsub, e.symm_apply_apply]

theorem isolated_of_loc {X : Type} [TopologicalSpace X] {x y : X}
    (h : LocEq x y) (hxopen : IsOpen ({x} : Set X)) : IsOpen ({y} : Set X) := by
  obtain ⟨U,V,hU,hV,hx,hy,e,he⟩ := h
  have hs : IsOpen ({⟨x,hx⟩} : Set U) := by
    convert hxopen.preimage (continuous_subtype_val : Continuous (Subtype.val : U → X)) using 1
    ext a
    simp [Subtype.ext_iff]
  have ht := (hV.isOpenMap_subtype_val.comp e.isOpenMap) _ hs
  simpa [Function.comp_def, he] using ht

theorem loc_of_isolated {X : Type} [TopologicalSpace X] {x y : X}
    (hx : IsOpen ({x} : Set X)) (hy : IsOpen ({y} : Set X)) : LocEq x y := by
  refine ⟨{x},{y},hx,hy,by simp,by simp,?_ ,?_⟩
  · exact
      { toFun := fun _ => ⟨y, by simp⟩
        invFun := fun _ => ⟨x, by simp⟩
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }
  · rfl

theorem top_not_open : ¬ IsOpen ({⊤} : Set ℕ∞) := by
  intro h
  have ht := ENat.tendsto_natCast_nhds_top (h.mem_nhds (by simp))
  have hs : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [ht] with n hn
    exact ENat.natCast_ne_top n hn
  obtain ⟨n, hn⟩ := hs.exists
  exact hn

theorem class_top : {z : ℕ∞ | LocEq (⊤ : ℕ∞) z} = {⊤} := by
  ext z
  constructor
  · intro h
    by_contra hz
    exact top_not_open (isolated_of_loc (loc_symm h) (ENat.isOpen_singleton hz))
  · intro hz
    have : z = ⊤ := hz
    subst z
    exact ⟨univ,univ,isOpen_univ,isOpen_univ,mem_univ _,mem_univ _,Homeomorph.refl _,rfl⟩

theorem class_zero : {z : ℕ∞ | LocEq (0 : ℕ∞) z} = ({⊤} : Set ℕ∞)ᶜ := by
  ext z
  constructor
  · intro h hz
    have : z = ⊤ := hz
    subst z
    exact top_not_open (isolated_of_loc h (ENat.isOpen_singleton (by simp)))
  · intro hz
    exact loc_of_isolated (ENat.isOpen_singleton (by simp)) (ENat.isOpen_singleton hz)

theorem local_circle : LocEq (Sum.inl (0 : ℝ) : ℝ ⊕ Circle) (Sum.inr 1) := by
  obtain ⟨e, he, hfun⟩ := isLocalHomeomorph_circleExp 0
  have he1 : e 0 = 1 := by rw [← hfun, Circle.exp_zero]
  have ht : (1 : Circle) ∈ e.target := he1 ▸ e.map_source he
  let l := (IsEmbedding.inl : IsEmbedding (Sum.inl : ℝ → ℝ ⊕ Circle)).homeomorphImage e.source
  let r := (IsEmbedding.inr : IsEmbedding (Sum.inr : Circle → ℝ ⊕ Circle)).homeomorphImage e.target
  refine ⟨_,_,isOpenMap_inl _ e.open_source,isOpenMap_inr _ e.open_target,
    ⟨0,he,rfl⟩,⟨1,ht,rfl⟩,l.symm.trans (e.toHomeomorphSourceTarget.trans r),?_⟩
  have hl : l.symm ⟨Sum.inl 0,⟨0,he,rfl⟩⟩ = ⟨0,he⟩ := by
    apply l.injective
    rw [l.apply_symm_apply]
    rfl
  change (r (e.toHomeomorphSourceTarget (l.symm _)) : ℝ ⊕ Circle) = Sum.inr 1
  rw [hl]
  change Sum.inr (e 0) = Sum.inr 1
  rw [he1]

theorem no_global : ¬ ∃ h : (ℝ ⊕ Circle) ≃ₜ (ℝ ⊕ Circle),
    h (Sum.inl 0) = Sum.inr 1 := by
  rintro ⟨h, hh⟩
  let L := range (Sum.inl : ℝ → ℝ ⊕ Circle)
  let R := range (Sum.inr : Circle → ℝ ⊕ Circle)
  have hL : IsClopen L := ⟨isClosed_range_inl,isOpen_range_inl⟩
  have hR : IsClopen R := ⟨isClosed_range_inr,isOpen_range_inr⟩
  have hcL : IsPreconnected L := isPreconnected_range continuous_inl
  have hcR : IsPreconnected R := isPreconnected_range continuous_inr
  have hmemL : Sum.inl (0 : ℝ) ∈ L := mem_range_self _
  have hmemR : Sum.inr (1 : Circle) ∈ R := mem_range_self _
  have hpre : IsPreconnected (h ⁻¹' R) := h.isPreconnected_preimage.mpr hcR
  have heq : h ⁻¹' R = L := by
    apply Subset.antisymm
    · exact hpre.subset_isClopen hL ⟨Sum.inl 0, by simpa [hh] using hmemR, hmemL⟩
    · have hi := hcL.image h h.continuous.continuousOn
      have hsub : h '' L ⊆ R := hi.subset_isClopen hR
        ⟨Sum.inr 1, ⟨Sum.inl 0,hmemL,hh⟩, hmemR⟩
      exact image_subset_iff.mp hsub
  have hcompact : IsCompact R := by
    simpa [R, ← image_univ] using (isCompact_univ : IsCompact (univ : Set Circle)).image
      (continuous_inr : Continuous (Sum.inr : Circle → ℝ ⊕ Circle))
  have hcompactL : IsCompact L := heq ▸ h.isCompact_preimage.mpr hcompact
  apply noncompact_univ ℝ
  apply (IsEmbedding.inl : IsEmbedding (Sum.inl : ℝ → ℝ ⊕ Circle)).isCompact_iff.mpr
  simpa [L, image_univ] using hcompactL

end OMA.P_mo_264146

open OMA.P_mo_264146

theorem OMA.solution : type_of% @OMA.S_mo_264146.main := by
  rw [class_top, class_zero]
  exact ⟨⟨⟨top_not_open,isClosed_singleton⟩,
    ⟨isClosed_singleton.isOpen_compl, fun h => top_not_open (isClosed_compl_iff.mp h)⟩⟩,
    local_circle,no_global⟩
