import OMAStatements.S_mo_489562
import Mathlib

namespace OMA.W3006.H489562
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite OMA.S_mo_489562

universe u

noncomputable def homCongrAdd {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞] {A A' B B' : 𝒞}
    (e₁ : A ≅ A') (e₂ : B ≅ B') : (A ⟶ B) ≃+ (A' ⟶ B') where
  toFun f := e₁.inv ≫ f ≫ e₂.hom
  invFun g := e₁.hom ≫ g ≫ e₂.inv
  left_inv f := by simp
  right_inv g := by simp
  map_add' f g := by simp [Preadditive.add_comp, Preadditive.comp_add]

noncomputable def ffAdd {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [Preadditive 𝒞]
    [Preadditive 𝒟] (G : 𝒞 ⥤ 𝒟) [G.Additive] [G.Full] [G.Faithful] (A B : 𝒞) :
    (A ⟶ B) ≃+ (G.obj A ⟶ G.obj B) :=
  AddEquiv.ofBijective (G.mapAddHom (X := A) (Y := B)) ⟨G.map_injective, G.map_surjective⟩

variable {n : ℕ} {X : Scheme.{u}}

noncomputable def secEquiv (U : X.Opens) (A : EtaleModules n X) :
    supportedSections U A ≃+ (closedCoeff n U ⟶ A) where
  toFun f := cokernel.desc (openToWhole n U) f.val f.property
  invFun g := ⟨cokernel.π (openToWhole n U) ≫ g, by
    change openToWhole n U ≫ (cokernel.π (openToWhole n U) ≫ g) = 0
    exact cokernel.condition_assoc (openToWhole n U) g |>.trans zero_comp⟩
  left_inv f := Subtype.ext (cokernel.π_desc _ _ _)
  right_inv g := by
    apply coequalizer.hom_ext
    exact cokernel.π_desc _ _ _
  map_add' f g := by
    apply coequalizer.hom_ext
    change cokernel.π (openToWhole n U) ≫ cokernel.desc (openToWhole n U) (f + g).val (f + g).property =
      cokernel.π (openToWhole n U) ≫ (cokernel.desc (openToWhole n U) f.val f.property +
        cokernel.desc (openToWhole n U) g.val g.property)
    have h : ∀ (k : whole n X ⟶ A) (hk : openToWhole n U ≫ k = 0),
        cokernel.π (openToWhole n U) ≫ cokernel.desc (openToWhole n U) k hk = k :=
      fun k hk ↦ cokernel.π_desc _ _ _
    rw [Preadditive.comp_add, h, h, h]
    · rfl
    all_goals first | exact f.property | exact g.property | exact (f + g).property

noncomputable instance hdc : HasDerivedCategory (EtaleModules n X) :=
  OMA.S_mo_489562.instHasDerivedCategoryEtaleModules

/-- the single complex on the closed coefficients -/
noncomputable abbrev Kc (U : X.Opens) : CochainComplex (EtaleModules n X) ℤ :=
  (CochainComplex.singleFunctor (EtaleModules n X) 0).obj (closedCoeff n U)

noncomputable def cochEquiv (U : X.Opens) (L : CochainComplex (EtaleModules n X) ℤ) (k : ℤ) :
    supportedSections U (L.X k) ≃+ CochainComplex.HomComplex.Cochain (Kc U) L k :=
  (secEquiv U (L.X k)).trans (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add k)).symm

lemma desc_comp (U : X.Opens) {A B : EtaleModules n X} (f : supportedSections U A) (d : A ⟶ B) :
    secEquiv U A f ≫ d = cokernel.desc (openToWhole n U) (f.val ≫ d)
      (by
        have hf : openToWhole n U ≫ f.val = 0 := f.property
        rw [← Category.assoc, hf, zero_comp]) := by
  apply coequalizer.hom_ext
  change cokernel.π (openToWhole n U) ≫ (cokernel.desc (openToWhole n U) f.val f.property ≫ d) =
    cokernel.π (openToWhole n U) ≫ cokernel.desc (openToWhole n U) (f.val ≫ d) _
  rw [← Category.assoc, cokernel.π_desc, cokernel.π_desc]
  exact f.property

noncomputable def cplxIso (U : X.Opens) (L : CochainComplex (EtaleModules n X) ℤ) :
    supportedComplex U L ≅ CochainComplex.HomComplex (Kc U) L :=
  HomologicalComplex.Hom.isoOfComponents (fun k ↦ (cochEquiv U L k).toAddCommGrpIso) (by
    intro k l _
    ext f
    change CochainComplex.HomComplex.δ k l
        (CochainComplex.HomComplex.Cochain.fromSingleMk (secEquiv U (L.X k) f) (zero_add k)) =
      CochainComplex.HomComplex.Cochain.fromSingleMk
        (secEquiv U (L.X l) ⟨f.val ≫ L.d k l, _⟩) (zero_add l)
    rw [CochainComplex.HomComplex.Cochain.δ_fromSingleMk _ _ _ _ (zero_add l)]
    have h := desc_comp U (A := L.X k) f (L.d k l)
    exact congrArg (fun x ↦ CochainComplex.HomComplex.Cochain.fromSingleMk x (zero_add l)) h)

open CochainComplex.HomComplex in
noncomputable def stepB (U : X.Opens) (L : CochainComplex (EtaleModules n X) ℤ) :
    (supportedComplex U L).homology 2 ≃+
      ((HomotopyCategory.quotient _ _).obj (Kc U) ⟶
        (HomotopyCategory.quotient _ _).obj (L⟦(2 : ℤ)⟧)) :=
  ((HomologicalComplex.homologyMapIso (cplxIso U L) 2).addCommGroupIsoToAddEquiv.trans
    (homologyAddEquiv (Kc U) L 2)).trans (CohomologyClass.homAddEquiv (K := Kc U) (L := L) (n := 2))

noncomputable def stepC (U : X.Opens) {F : EtaleModules n X} (I : Resolution F) :
    ((HomotopyCategory.quotient _ _).obj (Kc U) ⟶
        (HomotopyCategory.quotient (EtaleModules n X) (ComplexShape.up ℤ)).obj
          ((shiftFunctor (CochainComplex (EtaleModules n X) ℤ) (2 : ℤ)).obj I.complex)) ≃+
      ((DerivedCategory.Qh (C := EtaleModules n X)).obj ((HomotopyCategory.quotient _ _).obj (Kc U)) ⟶
        (DerivedCategory.Qh (C := EtaleModules n X)).obj ((HomotopyCategory.quotient (EtaleModules n X) (ComplexShape.up ℤ)).obj
          ((shiftFunctor (CochainComplex (EtaleModules n X) ℤ) (2 : ℤ)).obj I.complex))) :=
  have := I.nonnegative
  have := I.injective
  have : I.complex.IsKInjective := CochainComplex.isKInjective_of_injective I.complex 0
  AddEquiv.ofBijective (DerivedCategory.Qh (C := EtaleModules n X)).mapAddHom
    (CochainComplex.IsKInjective.Qh_map_bijective _ _)

noncomputable def stepD (U : X.Opens) {F : EtaleModules n X} (I : Resolution F) :
    ((DerivedCategory.Qh (C := EtaleModules n X)).obj ((HomotopyCategory.quotient _ _).obj (Kc U)) ⟶
        (DerivedCategory.Qh (C := EtaleModules n X)).obj ((HomotopyCategory.quotient (EtaleModules n X) (ComplexShape.up ℤ)).obj
          ((shiftFunctor (CochainComplex (EtaleModules n X) ℤ) (2 : ℤ)).obj I.complex))) ≃+
      ((DerivedCategory.singleFunctor (EtaleModules n X) 0).obj (closedCoeff n U) ⟶
        ((DerivedCategory.singleFunctor (EtaleModules n X) 0).obj F)⟦(2 : ℤ)⟧) :=
  have := I.quasiIso
  homCongrAdd
    ((DerivedCategory.quotientCompQhIso (EtaleModules n X)).app (Kc U) ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ (EtaleModules n X) 0).app (closedCoeff n U)).symm)
    ((DerivedCategory.quotientCompQhIso (EtaleModules n X)).app _ ≪≫
      ((DerivedCategory.Q (C := EtaleModules n X)).commShiftIso (2 : ℤ)).app I.complex ≪≫
      (shiftFunctor (DerivedCategory (EtaleModules n X)) (2 : ℤ)).mapIso ((asIso ((DerivedCategory.Q (C := EtaleModules n X)).map I.ι)).symm ≪≫
        ((DerivedCategory.singleFunctorIsoCompQ (EtaleModules n X) 0).app F).symm))

noncomputable def stepE (U : X.Opens) (F : EtaleModules n X) :
    ((DerivedCategory.singleFunctor (EtaleModules n X) 0).obj (closedCoeff n U) ⟶
        ((DerivedCategory.singleFunctor (EtaleModules n X) 0).obj F)⟦(2 : ℤ)⟧) ≃+
      (inDegreeZero (closedCoeff n U) ⟶ (inDegreeZero F)⟦(2 : ℤ)⟧) :=
  (homCongrAdd (Iso.refl (DerivedCategory.Plus.ι.obj (inDegreeZero (closedCoeff n U))))
    (((DerivedCategory.Plus.ι.commShiftIso (2 : ℤ)).app (inDegreeZero F)).symm :
      (DerivedCategory.Plus.ι.obj (inDegreeZero F))⟦(2 : ℤ)⟧ ≅
        DerivedCategory.Plus.ι.obj ((inDegreeZero F)⟦(2 : ℤ)⟧))).trans
    (ffAdd DerivedCategory.Plus.ι _ _).symm

end OMA.W3006.H489562

theorem OMA.solution : type_of% @OMA.S_mo_489562.main := by
  intro n _ X _ U F _ I
  exact ⟨(OMA.W3006.H489562.stepB U I.complex).trans ((OMA.W3006.H489562.stepC U I).trans
    ((OMA.W3006.H489562.stepD U I).trans (OMA.W3006.H489562.stepE U F)))⟩
