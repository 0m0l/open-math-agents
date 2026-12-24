import OMAStatements.S_mo_489562

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OMA.S_mo_489562

namespace OMA.P_mo_489562

open CochainComplex CochainComplex.HomComplex

universe u

noncomputable section

def cokernelSectionsEquiv {C : Type*} [Category* C] [Abelian C]
    {A B : C} (j : A ⟶ B) (F : C) :
    (cokernel j ⟶ F) ≃+ ↥((Preadditive.leftComp F j).ker) where
  toFun f := ⟨cokernel.π j ≫ f, by
    change j ≫ (cokernel.π j ≫ f) = 0
    rw [← Category.assoc, cokernel.condition, zero_comp]⟩
  invFun f := cokernel.desc j f.val f.property
  left_inv f := by
    apply (cancel_epi (cokernel.π j)).mp
    exact cokernel.π_desc _ _ _
  right_inv f := Subtype.ext (cokernel.π_desc _ _ _)
  map_add' f g := Subtype.ext (Preadditive.comp_add _ _ _ _ f g)

def supportedSectionsEquiv {n : ℕ} {X : Scheme.{u}} (U : X.Opens)
    (F : EtaleModules n X) : (closedCoeff n U ⟶ F) ≃+ ↥(supportedSections U F) :=
  cokernelSectionsEquiv (openToWhole n U) F

def supportedComplexIso {n : ℕ} {X : Scheme.{u}} (U : X.Opens)
    (I : CochainComplex (EtaleModules n X) ℤ) :
    HomComplex ((CochainComplex.singleFunctor _ 0).obj (closedCoeff n U)) I ≅
      supportedComplex U I := by
  let K := (CochainComplex.singleFunctor _ 0).obj (closedCoeff n U)
  let e (j : ℤ) : Cochain K I j ≃+ supportedSections U (I.X j) :=
    (Cochain.fromSingleEquiv (zero_add j)).trans (supportedSectionsEquiv U (I.X j))
  refine HomologicalComplex.Hom.isoOfComponents
    (fun j ↦ (e j).toAddCommGrpIso) ?_
  intro k l _
  apply ConcreteCategory.hom_ext
  intro a
  obtain ⟨f, rfl⟩ := Cochain.fromSingleMk_surjective a k (zero_add k)
  apply Subtype.ext
  change (e k (Cochain.fromSingleMk f (zero_add k))).val ≫ I.d k l =
    (e l (δ k l (Cochain.fromSingleMk f (zero_add k)))).val
  rw [Cochain.δ_fromSingleMk f (zero_add k) l l (zero_add l)]
  have component (j : ℤ) (g : closedCoeff n U ⟶ I.X j) :
      e j (Cochain.fromSingleMk g (zero_add j)) = supportedSectionsEquiv U (I.X j) g :=
    congrArg (supportedSectionsEquiv U (I.X j))
      (Cochain.fromSingleEquiv_fromSingleMk g (zero_add j))
  rw [component k f, component l (f ≫ I.d k l)]
  exact Category.assoc _ _ _

end

end OMA.P_mo_489562

open OMA.P_mo_489562

theorem OMA.solution : type_of% @OMA.S_mo_489562.main := by
  intro n hn X base U F tate I
  let C := EtaleModules n X
  let : HasDerivedCategory C := HasDerivedCategory.standard C
  let K := (CochainComplex.singleFunctor C 0).obj (closedCoeff n U)
  let J := I.complex
  let : J.IsStrictlyGE 0 := I.nonnegative
  let (i : ℤ) : Injective (J.X i) := I.injective i
  let : J.IsKInjective := CochainComplex.isKInjective_of_injective J 0
  let : QuasiIso I.ι := I.quasiIso
  let q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let incl := DerivedCategory.Plus.ι (C := C)
  let source := inDegreeZero (closedCoeff n U)
  let target := (inDegreeZero F)⟦(2 : ℤ)⟧
  let sourceIso : DerivedCategory.Qh.obj (q.obj K) ≅ incl.obj source :=
    (DerivedCategory.quotientCompQhIso C).app K ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ C 0).app (closedCoeff n U)).symm
  let targetIso : DerivedCategory.Qh.obj (q.obj (J⟦(2 : ℤ)⟧)) ≅ incl.obj target :=
    (DerivedCategory.quotientCompQhIso C).app (J⟦(2 : ℤ)⟧) ≪≫
      (DerivedCategory.Q.commShiftIso (2 : ℤ)).app J ≪≫
      (shiftFunctor (DerivedCategory C) (2 : ℤ)).mapIso
        ((asIso (DerivedCategory.Q.map I.ι)).symm ≪≫
          ((DerivedCategory.singleFunctorIsoCompQ C 0).app F).symm) ≪≫
      (incl.commShiftIso (2 : ℤ)).symm.app (inDegreeZero F)
  let localize : (q.obj K ⟶ q.obj (J⟦(2 : ℤ)⟧)) ≃+
      (DerivedCategory.Qh.obj (q.obj K) ⟶ DerivedCategory.Qh.obj (q.obj (J⟦(2 : ℤ)⟧))) :=
    AddEquiv.ofBijective DerivedCategory.Qh.mapAddHom
      (CochainComplex.IsKInjective.Qh_map_bijective (q.obj K) (J⟦(2 : ℤ)⟧))
  let transport : (DerivedCategory.Qh.obj (q.obj K) ⟶
      DerivedCategory.Qh.obj (q.obj (J⟦(2 : ℤ)⟧))) ≃+ (incl.obj source ⟶ incl.obj target) :=
    { toEquiv := sourceIso.homCongr targetIso
      map_add' := by
        intro f g
        change sourceIso.inv ≫ (f + g) ≫ targetIso.hom =
          (sourceIso.inv ≫ f ≫ targetIso.hom) + (sourceIso.inv ≫ g ≫ targetIso.hom)
        simp only [Preadditive.add_comp, Preadditive.comp_add] }
  let includeHom : (source ⟶ target) ≃+ (incl.obj source ⟶ incl.obj target) :=
    AddEquiv.ofBijective incl.mapAddHom ⟨incl.map_injective, incl.map_surjective⟩
  exact ⟨(HomologicalComplex.homologyMapIso (supportedComplexIso U J).symm
    (2 : ℤ)).addCommGroupIsoToAddEquiv |>.trans
      (CochainComplex.HomComplex.homologyAddEquiv K J 2) |>.trans
      (CochainComplex.HomComplex.CohomologyClass.homAddEquiv (K := K) (L := J) (n := 2)) |>.trans
      localize |>.trans transport |>.trans includeHom.symm⟩
