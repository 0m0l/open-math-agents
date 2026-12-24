import OMAStatements.S_mo_286954

namespace Mo286954Proof

open AlgebraicGeometry CategoryTheory OMA.S_mo_286954

universe u

/-- For any `x : X`, the canonical map `k → 𝒪_{X, x} → κ(x)` from the algebraically closed base
field `k` to the residue field of the stalk at `x` is surjective. -/
private lemma residue_comp_scalars_surjective
    (k : Type u) [Field k] [IsAlgClosed k] (X : LocallyRingedSpace.{u})
    (MX : ClosedModel k X) (x : X) :
    Function.Surjective
      ((IsLocalRing.residue (X.presheaf.stalk x)).comp (MX.scalars x).hom) := by
  have : LocallyOfFiniteType MX.base := MX.locallyFiniteType
  have hx_closed : IsClosed ({MX.inclusion.base x} : Set MX.ambient) := by
    have hmem : MX.inclusion.base x ∈ closedPoints MX.ambient := by
      rw [← MX.image]
      exact ⟨x, rfl⟩
    exact hmem
  have : IsIso (MX.inclusion.stalkMap x) := MX.stalkIso x
  -- The residue map on the ambient scheme stalk factors through `residueFieldIsoBase`.
  let eRes : MX.ambient.residueField (MX.inclusion.base x) ≅ CommRingCat.of k :=
    residueFieldIsoBase MX.base (MX.inclusion.base x) hx_closed
  -- In `MX.ambient`, `fromSpecResidueField` is `Spec.map (residue _) ≫ fromSpecStalk _`.
  have hfactor :
      Spec.preimage (MX.ambient.fromSpecStalk (MX.inclusion.base x) ≫ MX.base) ≫
        MX.ambient.residue (MX.inclusion.base x) = eRes.inv := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, SpecMap_residueFieldIsoBase_inv,
      Scheme.fromSpecResidueField, Category.assoc]
  -- `MX.inclusion.stalkMap x` is a ring isomorphism between local rings.
  let stalkIso : MX.ambient.presheaf.stalk (MX.inclusion.base x) ≅ X.presheaf.stalk x :=
    asIso (MX.inclusion.stalkMap x)
  have hstalk_local : IsLocalHom stalkIso.hom.hom :=
    isLocalHom_of_isIso stalkIso.hom
  intro r
  obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective r
  set s₀ : MX.ambient.presheaf.stalk (MX.inclusion.base x) := stalkIso.inv.hom s
  -- `eRes.inv` is an isomorphism in `CommRingCat`, hence surjective as a function.
  have heRes_surj : Function.Surjective eRes.inv.hom :=
    ((ConcreteCategory.isIso_iff_bijective eRes.inv).mp inferInstance).2
  obtain ⟨c, hc⟩ := heRes_surj ((MX.ambient.residue (MX.inclusion.base x)).hom s₀)
  refine ⟨c, ?_⟩
  -- Show `MX.scalars x c` and `s` have the same residue in `X.presheaf.stalk x`.
  have hdiff_amb :
      (MX.ambient.residue (MX.inclusion.base x)).hom
        ((Spec.preimage (MX.ambient.fromSpecStalk (MX.inclusion.base x) ≫ MX.base)).hom c - s₀) = 0 := by
    rw [map_sub]
    have hc' : (MX.ambient.residue (MX.inclusion.base x)).hom
        ((Spec.preimage (MX.ambient.fromSpecStalk (MX.inclusion.base x) ≫ MX.base)).hom c) =
        eRes.inv.hom c := by
      have h := congr_arg (fun f : CommRingCat.of k ⟶ MX.ambient.residueField (MX.inclusion.base x) =>
        f.hom c) hfactor
      exact h
    rw [hc', hc, sub_self]
  -- In `MX.ambient`, `ker (MX.ambient.residue _)` is the maximal ideal of the stalk.
  have hmem_max₀ :
      (Spec.preimage (MX.ambient.fromSpecStalk (MX.inclusion.base x) ≫ MX.base)).hom c - s₀ ∈
        IsLocalRing.maximalIdeal (MX.ambient.presheaf.stalk (MX.inclusion.base x)) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hu' := hu.map (MX.ambient.residue (MX.inclusion.base x)).hom
    rw [hdiff_amb] at hu'
    exact not_isUnit_zero hu'
  -- Map by the local isomorphism `stalkIso.hom` into `IsLocalRing.maximalIdeal (X.presheaf.stalk x)`.
  have hmem_max :
      (MX.scalars x).hom c - s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have heq : stalkIso.hom.hom
        ((Spec.preimage (MX.ambient.fromSpecStalk (MX.inclusion.base x) ≫ MX.base)).hom c - s₀) =
        (MX.scalars x).hom c - s := by
      rw [map_sub]
      have hs0 : stalkIso.hom.hom s₀ = s := by
        change (stalkIso.inv ≫ stalkIso.hom).hom s = s
        rw [Iso.inv_hom_id]
        rfl
      rw [hs0]
      rfl
    rw [← heq] at hu
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem_max₀ (hstalk_local.map_nonunit _ hu)
  rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub]
  exact (IsLocalRing.residue_eq_zero_iff _).mpr hmem_max

private lemma main_proof (k : Type u) [Field k] [IsAlgClosed k]
    (X Y : LocallyRingedSpace.{u})
    (MX : ClosedModel k X) (MY : ClosedModel k Y)
    (f : X.toRingedSpace ⟶ Y.toRingedSpace)
    (overK : ∀ x, MY.scalars (f.hom.base x) ≫ f.hom.stalkMap x = MX.scalars x)
    (x : X) : IsLocalHom (f.hom.stalkMap x).hom := by
  constructor
  intro a ha_unit
  by_contra ha_not_unit
  have ha_max : a ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk (f.hom.base x)) :=
    (IsLocalRing.mem_maximalIdeal _).mpr ha_not_unit
  obtain ⟨c, hc⟩ := residue_comp_scalars_surjective k X MX x
    (IsLocalRing.residue (X.presheaf.stalk x) ((f.hom.stalkMap x).hom a))
  have hdiff_res :
      IsLocalRing.residue (X.presheaf.stalk x)
        ((f.hom.stalkMap x).hom (a - (MY.scalars (f.hom.base x)).hom c)) = 0 := by
    have hcomm : (f.hom.stalkMap x).hom ((MY.scalars (f.hom.base x)).hom c) = (MX.scalars x).hom c := by
      have h := congr_arg (fun g : CommRingCat.of k ⟶ X.presheaf.stalk x => g.hom c) (overK x)
      exact h
    rw [map_sub, hcomm, map_sub]
    rw [RingHom.comp_apply] at hc
    rw [hc, sub_self]
  by_cases hc0 : c = 0
  · subst hc0
    rw [map_zero, sub_zero] at hdiff_res
    have hnonunit : ¬ IsUnit ((f.hom.stalkMap x).hom a) :=
      (IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp hdiff_res)
    exact hnonunit ha_unit
  · have hc_unit : IsUnit ((MY.scalars (f.hom.base x)).hom c) :=
      (Ne.isUnit hc0).map (MY.scalars (f.hom.base x)).hom
    have hneg_unit : IsUnit (-(MY.scalars (f.hom.base x)).hom c) := hc_unit.neg
    have hsub_unit : IsUnit (a - (MY.scalars (f.hom.base x)).hom c) := by
      by_contra hnu
      have hsub_max : a - (MY.scalars (f.hom.base x)).hom c ∈
          IsLocalRing.maximalIdeal (Y.presheaf.stalk (f.hom.base x)) :=
        (IsLocalRing.mem_maximalIdeal _).mpr hnu
      have hmem_c : (MY.scalars (f.hom.base x)).hom c ∈
          IsLocalRing.maximalIdeal (Y.presheaf.stalk (f.hom.base x)) := by
        have := (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f.hom.base x))).sub_mem ha_max hsub_max
        simpa using this
      exact (IsLocalRing.mem_maximalIdeal _).mp hmem_c hc_unit
    have hmap_unit : IsUnit ((f.hom.stalkMap x).hom (a - (MY.scalars (f.hom.base x)).hom c)) :=
      hsub_unit.map (f.hom.stalkMap x).hom
    have hnonunit : ¬ IsUnit ((f.hom.stalkMap x).hom (a - (MY.scalars (f.hom.base x)).hom c)) :=
      (IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp hdiff_res)
    exact hnonunit hmap_unit

end Mo286954Proof

theorem OMA.solution : type_of% @OMA.S_mo_286954.main :=
  Mo286954Proof.main_proof
