import OMAStatements.S_mo_67489
open OMA.S_mo_67489 Set

theorem OMA.solution : type_of% @OMA.S_mo_67489.main := by
  classical
  intro G X _ _ _ _ H Y hits reflects
  let F := shrinkMap H Y
  have hc : Continuous F := continuous_subtype_val.quotient_map' _
  have inj : Function.Injective F := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ y =>
      induction b using Quotient.inductionOn with
      | _ z =>
        intro h
        exact Quotient.sound (reflects y z (Quotient.exact h))
  have sur : Function.Surjective F := by
    intro a
    induction a using Quotient.inductionOn with
    | _ x =>
      obtain ⟨y,hy⟩ := hits x
      exact ⟨Quotient.mk _ y, (Quotient.sound hy).symm⟩
  let e := Equiv.ofBijective F ⟨inj, sur⟩
  refine ⟨hc, ⟨inj,sur⟩, ?_⟩
  rintro (ho | ⟨hK, ht⟩)
  · have op : IsOpenMap F := by
      let q := Quotient.mk (MulAction.orbitRel H Y)
      let p := Quotient.mk (MulAction.orbitRel G X)
      have hp : IsOpenMap p := MulAction.isOpenQuotientMap_quotientMk.isOpenMap
      have compOpen : IsOpenMap (F ∘ q) := hp.comp ho.isOpenMap_subtype_val
      intro U hU
      have hs : Function.Surjective q := Quotient.mk_surjective
      have h := compOpen (q ⁻¹' U) (continuous_quotient_mk'.isOpen_preimage _ hU)
      rwa [Set.image_comp, Set.image_preimage_eq _ hs] at h
    exact ⟨e.toHomeomorphOfContinuousOpen hc op, rfl⟩
  · let _ : T2Space (Quotient (MulAction.orbitRel G X)) := ht
    let _ : CompactSpace Y := isCompact_iff_compactSpace.mp hK
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hc, rfl⟩

