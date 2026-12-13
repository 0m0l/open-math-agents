import OMAStatements.S_mo_280709

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

universe v

namespace MO280709Proof

variable {X Y : Scheme.{v}}

/-- A local overring of a valuation ring in its fraction field is the valuation ring. -/
private lemma isIso_stalkMap_of_coheight_le_one [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y] (f : X ⟶ Y) [Surjective f]
    [IsIso (f.stalkMap (genericPoint X))] (x : X)
    [IsIntegrallyClosed (Y.presheaf.stalk (f x))] (h : coheight (f x) ≤ 1) :
    IsIso (f.stalkMap x) := by
  let R := Y.presheaf.stalk (f x)
  let S := X.presheaf.stalk x
  have : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le h
  have hnormal : IsIntegrallyClosed R ∧
      ∀ P : Ideal R, P ≠ ⊥ → P.IsPrime → P = IsLocalRing.maximalIdeal R :=
    ⟨inferInstance, fun P hP hPrime ↦
      IsLocalRing.eq_maximalIdeal (hPrime.isMaximal_of_ne_bot hP)⟩
  have : ValuationRing R :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 3 1).mp hnormal
  have hη : f (genericPoint X) = genericPoint Y := by
    apply IsGenericPoint.eq _ (genericPoint_spec Y)
    simpa only [Set.image_univ, f.denseRange.closure_range] using
      (genericPoint_spec X).image f.continuous
  let e : Y.functionField ≅ X.functionField :=
    Y.presheaf.stalkCongr (Inseparable.of_eq hη.symm) ≪≫ asIso (f.stalkMap (genericPoint X))
  let ιX : S ⟶ X.functionField := X.presheaf.stalkSpecializes (genericPoint_specializes x)
  let ιY : R ⟶ Y.functionField := Y.presheaf.stalkSpecializes (genericPoint_specializes (f x))
  have hcomm : f.stalkMap x ≫ ιX = ιY ≫ e.hom := by
    have hfactor : ιY ≫ (Y.presheaf.stalkCongr (Inseparable.of_eq hη.symm)).hom =
        Y.presheaf.stalkSpecializes (f.base.hom.map_specializes (genericPoint_specializes x)) :=
      Y.presheaf.stalkSpecializes_comp (specializes_of_eq hη) (genericPoint_specializes (f x))
    simp only [e, Iso.trans_hom, asIso_hom, ← Category.assoc, hfactor]
    exact (f.stalkSpecializes_stalkMap (genericPoint X) x (genericPoint_specializes x)).symm
  let g : S →+* Y.functionField := (ιX ≫ e.inv).hom
  have hg : g.comp (f.stalkMap x).hom = algebraMap R Y.functionField := by
    rw [← CommRingCat.hom_comp, ← Category.assoc, hcomm, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    rfl
  have hbij := bijective_rangeRestrict_comp_of_valuationRing (f.stalkMap x).hom g hg
  have hginj : Function.Injective g :=
    (ConcreteCategory.bijective_of_isIso e.inv).1.comp (IsFractionRing.injective S X.functionField)
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro a b hab
    exact hbij.1 (congrArg g.rangeRestrict hab)
  · intro s
    obtain ⟨r, hr⟩ := hbij.2 ⟨g s, s, rfl⟩
    exact ⟨r, hginj (congrArg Subtype.val hr)⟩

/-- Extend the inverse on stalks to a section. Its image is closed and dense, so it is an isomorphism. -/
private lemma exists_isIso_restriction [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsSeparated f] [LocallyOfFiniteType f]
    (x : X) [IsIso (f.stalkMap x)] :
    ∃ U : Y.Opens, f x ∈ U ∧ IsIso (f ∣_ U) := by
  let φ := Spec.map (inv (f.stalkMap x)) ≫ X.fromSpecStalk x
  have hφ : φ ≫ f = Y.fromSpecStalk (f x) ≫ 𝟙 Y := by
    simp only [φ, Category.assoc, Category.comp_id, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Spec.map_comp_assoc, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
  obtain ⟨U, hxU, s, hs, hsf⟩ := spread_out_of_isGermInjective' (𝟙 Y) f φ hφ
  simp only [Category.comp_id] at hsf
  have : IsDominant (X.fromSpecStalk x) := by
    have hη : genericPoint X ∈ Set.range (X.fromSpecStalk x) := by
      rw [Scheme.range_fromSpecStalk]
      exact genericPoint_specializes x
    have hd : Dense ({genericPoint X} : Set X) := dense_iff_closure_eq.mpr (genericPoint_closure X)
    exact ⟨hd.mono (Set.singleton_subset_iff.mpr hη)⟩
  have : IsDominant φ := by dsimp [φ]; infer_instance
  have : IsDominant (U.fromSpecStalkOfMem (f x) hxU ≫ s) := hs ▸ ‹IsDominant φ›
  have : IsDominant s := IsDominant.of_comp (U.fromSpecStalkOfMem (f x) hxU) s
  let t := (isPullback_morphismRestrict f U).lift (𝟙 U.toScheme) s (by simpa using hsf.symm)
  have htf : t ≫ f ∣_ U = 𝟙 U.toScheme := (isPullback_morphismRestrict f U).lift_fst _ _ _
  have htι : t ≫ (f ⁻¹ᵁ U).ι = s := (isPullback_morphismRestrict f U).lift_snd _ _ _
  have : IsDominant (t ≫ (f ⁻¹ᵁ U).ι) := htι.symm ▸ ‹IsDominant s›
  have : IsDominant t := IsDominant.of_comp_of_isOpenImmersion t (f ⁻¹ᵁ U).ι
  have : IsClosedImmersion (t ≫ f ∣_ U) := htf.symm ▸ inferInstance
  have : IsClosedImmersion t := IsClosedImmersion.of_comp t (f ∣_ U)
  have : Surjective t := surjective_of_isDominant_of_isClosed_range t t.isClosedEmbedding.isClosed_range
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨x, hxU⟩⟩
  have : IsIso t := isIso_of_isClosedImmersion_of_surjective t
  have : IsIso (t ≫ f ∣_ U) := htf.symm ▸ inferInstance
  exact ⟨U, hxU, IsIso.of_isIso_comp_left t (f ∣_ U)⟩

end MO280709Proof

theorem OMA.solution : type_of% @OMA.S_mo_280709.main := by
  classical
  intro k _ X Y _ _ pX pY _ _ _ _ _ _ f _ hfp _ hnormal
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian pY
  have : IsSeparated (f ≫ pY) := hfp.symm ▸ inferInstance
  have : IsSeparated f := IsSeparated.of_comp f pY
  have : LocallyOfFiniteType (f ≫ pY) := hfp.symm ▸ inferInstance
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f pY
  have hlocal (y : {y : Y // coheight y ≤ 1}) : ∃ V : Y.Opens, y.val ∈ V ∧ IsIso (f ∣_ V) := by
    obtain ⟨x, hx⟩ := f.surjective y.val
    have : IsIntegrallyClosed (Y.presheaf.stalk (f x)) := hnormal (f x)
    have : IsIso (f.stalkMap x) :=
      MO280709Proof.isIso_stalkMap_of_coheight_le_one f x (by simpa only [hx] using y.property)
    simpa only [hx] using MO280709Proof.exists_isIso_restriction f x
  choose V hmem hiso using hlocal
  let U : Y.Opens := ⨆ y, V y
  refine ⟨U, ?_, ?_⟩
  · let cover := Scheme.Opens.iSupOpenCover V
    refine (IsZariskiLocalAtTarget.iff_of_openCover (P := .isomorphisms _) cover).mpr fun y ↦ ?_
    refine (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _)
      ((morphismRestrictRestrict ..).symm ≪≫ morphismRestrictOpensRange ..)).mp ?_
    have heq : (⨆ i, V i).ι ''ᵁ (cover.f y).opensRange = V y := by
      simp only [Scheme.Opens.iSupOpenCover, cover, ← Scheme.Hom.opensRange_comp,
        Scheme.homOfLE_ι, Scheme.Opens.opensRange_ι]
    change IsIso (f ∣_ ((⨆ i, V i).ι ''ᵁ (cover.f y).opensRange))
    rw [heq]
    exact hiso y
  · intro y hy
    by_contra hn
    let z : {y : Y // coheight y ≤ 1} := ⟨y, ENat.lt_two_iff.mp (lt_of_not_ge hn)⟩
    exact hy (le_iSup V z (hmem z))
