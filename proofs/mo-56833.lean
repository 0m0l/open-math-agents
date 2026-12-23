import OMAStatements.S_mo_56833

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open OMA.S_mo_56833

namespace OMA.P_mo_56833

universe u

lemma exists_collapse (X : LocallyRingedSpace.{u}) [DiscreteTopology X]
    (p : X) (f : X ⟶ X) (hf : ∀ x : X, x = p ∨ f.base x = p) :
    ∃ g : X ⟶ X, ∀ x : X, g.base x = p := by
  classical
  let o (x : X) := Opens.isOpenEmbedding (X := X.toTopCat) ⟨{x}, isOpen_discrete _⟩
  let R x := X.restrict (o x)
  let i x : R x ⟶ X := X.ofRestrict (o x)
  have hC := LocallyRingedSpace.coproductCofanIsColimit (Discrete.functor R)
  let j x := (LocallyRingedSpace.coproductCofan (Discrete.functor R)).ι.app ⟨x⟩
  let J := hC.desc (Cofan.mk X i)
  have fac x : j x ≫ J = i x := hC.fac _ _
  let q x : R x := ⟨x, rfl⟩
  have ex (z : (LocallyRingedSpace.coproduct (Discrete.functor R))) : ∃ x, (j x).base (q x) = z := by
    obtain ⟨⟨x⟩, y, hy⟩ := SheafedSpace.colimit_exists_rep
      (Discrete.functor R ⋙ LocallyRingedSpace.forgetToSheafedSpace) z
    obtain rfl : y = q x := Subtype.ext y.2
    exact ⟨x, hy⟩
  have app x : J.base ((j x).base (q x)) = x := congr(($(fac x)).base (q x))
  have : IsIso J := by
    have st : ∀ z, IsIso (J.stalkMap z) := fun z => by
      obtain ⟨x, rfl⟩ := ex z
      have : IsIso ((j x).stalkMap (q x)) := SheafedSpace.IsOpenImmersion.stalk_iso
        (colimit.ι (Discrete.functor R ⋙ LocallyRingedSpace.forgetToSheafedSpace) ⟨x⟩) (q x)
      have : IsIso ((j x ≫ J).stalkMap (q x)) := by
        rw [fac]
        exact LocallyRingedSpace.ofRestrict_stalkMap_isIso X (o x) _
      rw [LocallyRingedSpace.stalkMap_comp] at this
      exact @IsIso.of_isIso_comp_right _ _ _ _ _
        (J.stalkMap ((j x).base (q x))) ((j x).stalkMap (q x)) ‹_› this
    have : LocallyRingedSpace.IsOpenImmersion J := by
      refine LocallyRingedSpace.IsOpenImmersion.of_stalk_iso _
        (.of_continuous_injective_isOpenMap J.base.hom.continuous (fun z w h => ?_)
          fun _ _ => @isOpen_discrete X _ ‹_› _)
      obtain ⟨x, rfl⟩ := ex z
      obtain ⟨y, rfl⟩ := ex w
      rw [app, app] at h
      rw [h]
    have : Epi J.base := (TopCat.epi_iff_surjective _).mpr fun x => ⟨_, app x⟩
    exact LocallyRingedSpace.IsOpenImmersion.to_iso _
  let inc x : R x ⟶ X := if x = p then i x else i x ≫ f
  refine ⟨inv J ≫ hC.desc (Cofan.mk X inc), fun x => ?_⟩
  have h : i x ≫ inv J ≫ hC.desc (Cofan.mk X inc) = inc x := by
    rw [← fac, Category.assoc, IsIso.hom_inv_id_assoc]
    exact hC.fac _ _
  refine congr(($h).base (q x)).trans ?_
  by_cases h : x = p
  · simp only [inc, if_pos h]
    exact h
  · simp only [inc, if_neg h]
    exact (hf x).resolve_left h

end OMA.P_mo_56833

open OMA.P_mo_56833

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_56833.main) := by
  rintro ⟨F, _, _, ⟨e⟩⟩
  let two : FiniteZeroSymp := ⟨⟨TopCat.of (ULift Bool)⟩,
    inferInstanceAs (Finite (ULift Bool)), inferInstanceAs (DiscreteTopology (ULift Bool))⟩
  let flip : two ⟶ two := ⟨⟨TopCat.isoOfHomeo
    (Homeomorph.ofDiscrete (Equiv.ulift.trans (Equiv.boolNot.trans Equiv.ulift.symm)))⟩⟩
  let X := F.obj two
  let t : X ≃ₜ ULift Bool := TopCat.homeoOfIso (e.app two)
  have := t.symm.discreteTopology
  let p : X := t.symm ⟨false⟩
  let q : X := t.symm ⟨true⟩
  obtain ⟨g, hg⟩ := exists_collapse X p (F.map flip) fun x => by
    have step : t ((F.map flip).base x) = ⟨!(t x).down⟩ :=
      ConcreteCategory.congr_hom (e.hom.naturality flip) x
    obtain ⟨y, rfl⟩ := t.symm.surjective x
    rcases y with ⟨_ | _⟩
    · exact .inl rfl
    · exact .inr (t.injective (by simpa [p] using step))
  have ha : IsIso (F.preimage g) :=
    (finiteDiscrete.isoMk (asIso (F.preimage g).hom)).isIso_hom
  have : IsIso g := F.map_preimage g ▸ inferInstance
  have inj : Function.Injective g.base :=
    (TopCat.homeoOfIso (asIso (LocallyRingedSpace.forgetToTop.map g))).injective
  have hpq : p = q := inj ((hg p).trans (hg q).symm)
  exact Bool.false_ne_true (congrArg ULift.down (t.symm.injective hpq))
