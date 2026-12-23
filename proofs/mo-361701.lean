import OMAStatements.S_mo_361701

open CategoryTheory CategoryTheory.MorphismProperty OMA.S_mo_361701

universe u

namespace HornConstruction

private theorem factor :
    ∃ F : FunctorialFactorizationData (leftAnodyne.{u}) (leftFibrations.{u}),
      ∀ f : Arrow SSet.{u},
        transfiniteCompositionsOfShape (coproducts.{u} leftHorns.{u}).pushouts ℕ
          (F.i.app f) := by
  letI := Cardinal.fact_isRegular_aleph0.{u}
  letI := Cardinal.orderBotAleph0OrdToType.{u}
  haveI : MorphismProperty.IsSmall.{u} leftHorns.{u} := by
    unfold leftHorns
    haveI (n : ℕ) : MorphismProperty.IsSmall.{u}
        (MorphismProperty.ofHoms.{u}
          (fun i : Fin (n + 1) ↦ (SSet.horn.{u} (n + 1) i.castSucc).ι)) :=
      isSmall_ofHoms ..
    exact isSmall_iSup _
  haveI : IsCardinalForSmallObjectArgument leftHorns.{u} Cardinal.aleph0.{u} := {
    preservesColimit {A B X Y} i hi f hf := by
      haveI : IsFinitelyPresentable.{u} A := by
        simp only [leftHorns, iSup_iff] at hi
        obtain ⟨n, ⟨j⟩⟩ := hi
        infer_instance
      infer_instance
  }
  refine ⟨SmallObject.functorialFactorizationData leftHorns.{u} Cardinal.aleph0.{u}, ?_⟩
  intro f
  let e : ℕ ≃o Cardinal.aleph0.{u}.ord.ToType :=
    ULift.orderIso.{u}.symm.trans
      (OrderIso.ofRelIsoLT (Nonempty.some (by simp [← Ordinal.type_eq])))
  rw [MorphismProperty.transfiniteCompositionsOfShape_eq_of_orderIso _ e]
  exact SmallObject.transfiniteCompositionsOfShape_ιObj leftHorns.{u} Cardinal.aleph0.{u} f.hom

end HornConstruction

theorem OMA.solution : type_of% @OMA.S_mo_361701.main :=
  HornConstruction.factor
