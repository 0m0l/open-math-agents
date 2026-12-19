import OMAStatements.S_mo_265092
import Mathlib

-- Problem: mo-265092
-- Upstream: https://mathoverflow.net/questions/265092
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_265092
open CategoryTheory Limits Localization.Construction OMA.S_mo_265092
open CochainComplex HomComplex

lemma locZero {C : Type*} [Category* C] [HasZeroObject C]
    (W : MorphismProperty C) (X : C) (h : IsZero X) : IsZero (W.Q.obj X) := by
  let := h.hasZeroMorphisms
  let F := (Functor.const W.Localization).obj (W.Q.obj X)
  let a : W.Q ⋙ F ⟶ W.Q ⋙ 𝟭 _ :=
    { app := fun Y => W.Q.map (0 : X ⟶ Y)
      naturality := by
        intro Y Z f
        change 𝟙 _ ≫ _ = W.Q.map _ ≫ W.Q.map f
        simp [← Functor.map_comp] }
  let b : W.Q ⋙ 𝟭 _ ⟶ W.Q ⋙ F :=
    { app := fun Y => W.Q.map (0 : Y ⟶ X)
      naturality := by
        intro Y Z f
        change W.Q.map f ≫ W.Q.map _ = _ ≫ 𝟙 _
        simp [← Functor.map_comp] }
  have ha : (natTransExtension a).app (W.Q.obj X) = 𝟙 (W.Q.obj X) := by
    rw [natTransExtension_app, NatTransExtension.app_eq]
    exact (congrArg W.Q.map (h.eq_of_src 0 (𝟙 X))).trans (W.Q.map_id X)
  have hb : (natTransExtension b).app (W.Q.obj X) = 𝟙 (W.Q.obj X) := by
    rw [natTransExtension_app, NatTransExtension.app_eq]
    exact (congrArg W.Q.map (h.eq_of_src 0 (𝟙 X))).trans (W.Q.map_id X)
  constructor
  · intro Y
    refine ⟨⟨⟨(natTransExtension a).app Y⟩, fun f => ?_⟩⟩
    have e := (natTransExtension a).naturality f
    rw [ha] at e
    simpa [F] using e.symm
  · intro Y
    refine ⟨⟨⟨(natTransExtension b).app Y⟩, fun f => ?_⟩⟩
    have e := (natTransExtension b).naturality f
    rw [hb] at e
    simpa [F] using e

abbrev P := ModuleCat.of ℤ ℤ

lemma classes (K : IntegerComplex) (j : ℤ) :
    Nonempty (CohomologyClass (integerGenerator j) K 0 ≃+ (P ⟶ K.homology j)) := by
  unfold integerGenerator
  let a : (P ⟶ K.cycles j) →+ CohomologyClass ((singleFunctor IntegerModules j).obj P) K 0 :=
    AddMonoidHom.mk' (fun f => CohomologyClass.mk
      (Cocycle.fromSingleMk (f ≫ K.iCycles j) (add_zero j) (j+1) rfl (by simp))) (by
        intro f g
        simp only [Preadditive.add_comp]
        rw [Cocycle.fromSingleMk_add _ _ _ _ _ (by simp) (by simp), CohomologyClass.mk_add])
  let b : (P ⟶ K.cycles j) →+ (P ⟶ K.homology j) :=
    AddMonoidHom.mk' (fun f => f ≫ K.homologyπ j) (by intros; simp)
  have sa : Function.Surjective a := by
    intro x
    obtain ⟨y, rfl⟩ := x.mk_surjective
    obtain ⟨f, hf, rfl⟩ := Cocycle.fromSingleMk_surjective y j (add_zero j) (j+1) rfl
    refine ⟨K.liftCycles f (j+1) (by simp) hf, ?_⟩
    simp [a]
  have sb : Function.Surjective b := fun f =>
    ⟨Projective.factorThru f _, Projective.factorThru_comp f (K.homologyπ j)⟩
  have e : a.ker = b.ker := by
    ext f
    simp only [AddMonoidHom.mem_ker, a, b, AddMonoidHom.mk'_apply,
      CohomologyClass.mk_eq_zero_iff]
    rw [Cocycle.fromSingleMk_mem_coboundaries_iff _ _ _ _ _ (j-1) (by omega)]
    constructor
    · rintro ⟨g, hg⟩
      have h : f = g ≫ K.toCycles (j-1) j := by
        rw [← cancel_mono (K.iCycles j)]
        simp [hg]
      simp [h]
    · intro h
      obtain ⟨A, π, _, g, hg⟩ :=
        (K.comp_homologyπ_eq_zero_iff_up_to_refinements (j-1) j (by simp) f).mp h
      refine ⟨Projective.factorThru (𝟙 P) π ≫ g, ?_⟩
      rw [Category.assoc, ← K.toCycles_i, ← Category.assoc g, ← hg]
      simp
  exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective a sa).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq e).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective b sb))⟩

noncomputable def transport {C : Type*} [Category* C] [Preadditive C]
    {A B D E : C} (i : A ≅ B) (k : D ≅ E) : (A ⟶ D) ≃+ (B ⟶ E) where
  toEquiv := Iso.homCongr i k
  map_add' := by intros; simp [Iso.homCongr]

noncomputable def evaluate {R : Type} [CommRing R] (N : ModuleCat.{0} R) :
    (ModuleCat.of R R ⟶ N) ≃+ N :=
  ModuleCat.homAddEquiv.trans (LinearMap.ringLmapEquivSelf R R N).toAddEquiv

lemma derived [HasDerivedCategory.{1} IntegerModules] (K : IntegerComplex) (j : ℤ) :
    Nonempty ((DerivedCategory.Q.obj (integerGenerator j) ⟶ DerivedCategory.Q.obj K) ≃+
      K.homology j) := by
  have hp : ∀ i, Projective ((integerGenerator j).X i) := by
    intro i
    by_cases h : i = j
    · subst i
      exact Projective.of_iso
        (HomologicalComplex.singleObjXSelf (.up ℤ) j P).symm inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) j P i h).projective
  have hs : (integerGenerator j).IsStrictlyLE j := by
    unfold integerGenerator
    infer_instance
  have hk := isKProjective_of_projective (integerGenerator j) j
  let T := HomotopyCategory.quotient IntegerModules (.up ℤ)
  let e := DerivedCategory.quotientCompQhIso IntegerModules
  let d := AddEquiv.ofBijective DerivedCategory.Qh.mapAddHom
    (IsKProjective.Qh_map_bijective (integerGenerator j) (T.obj K))
  let s : K⟦(0 : ℤ)⟧ ≅ K := (shiftFunctorZero _ ℤ).app K
  obtain ⟨c⟩ := classes K j
  let m : (P ⟶ K.homology j) ≃+ K.homology j :=
    evaluate (K.homology j)
  refine ⟨(transport (e.app (integerGenerator j)).symm (e.app K).symm).trans ?_⟩
  refine d.symm.trans ?_
  refine (transport (Iso.refl _) (T.mapIso s.symm)).trans ?_
  exact CohomologyClass.homAddEquiv.symm.trans (c.trans m)

end OMA.Aux_mo_265092

open CategoryTheory Limits OMA.S_mo_265092 OMA.Aux_mo_265092

theorem OMA.solution : type_of% @OMA.S_mo_265092.main := by
  constructor
  · intro C _ _ _ W
    have t : IsZero (⊤_ C) :=
      (isZero_zero C).of_iso (terminalIsTerminal.uniqueUpToIso HasZeroObject.zeroIsTerminal)
    let := t.hasZeroMorphisms
    have z : IsZero (terminalSphere C) := by
      unfold terminalSphere
      rw [IsZero.iff_id_eq_zero]
      apply coprod.hom_ext <;> apply t.eq_of_src
    have h := locZero W _ z
    refine ⟨h, fun A q hq => ?_⟩
    have := Localization.inverts W.Q W q hq
    exact h.of_iso (asIso (W.Q.map q))
  · let := integerDerived
    exact derived
