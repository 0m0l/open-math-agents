import OMAStatements.S_mo_356057

open OMA.S_mo_356057
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_356057.main := by
  constructor
  · intro C inst
    exact ⟨(skeletonEquivalence C).symm⟩
  · intro C instC D instD hC hD F
    have hinj : Function.Injective F.functor.obj := by
      intro X Y h
      exact hC ⟨F.functor.preimageIso (eqToIso h)⟩
    have hsurj : Function.Surjective F.functor.obj := by
      intro X
      exact ⟨F.inverse.obj X, hD ⟨F.counitIso.app X⟩⟩
    let e : C ≃ D := Equiv.ofBijective F.functor.obj ⟨hinj, hsurj⟩
    let G : D ⥤ C :=
      { obj := e.symm
        map := fun {X Y} f => F.functor.preimage
          (eqToHom (e.apply_symm_apply X) ≫ f ≫ eqToHom (e.apply_symm_apply Y).symm)
        map_id := by
          intro X
          apply F.functor.map_injective
          simp
          change eqToHom (e.apply_symm_apply X) ≫
            eqToHom (e.apply_symm_apply X).symm = 𝟙 (e (e.symm X))
          rw [eqToHom_trans]
          rfl
        map_comp := by
          intro X Y Z f g
          apply F.functor.map_injective
          simp [Category.assoc]
          erw [eqToHom_trans_assoc (e.apply_symm_apply Y).symm (e.apply_symm_apply Y)]
          simp }
    refine ⟨G, ?_, ?_⟩
    · refine CategoryTheory.Functor.ext (fun X => e.symm_apply_apply X) (fun X Y f => ?_)
      apply F.functor.map_injective
      have hmap : ∀ {A B : C} (h : A = B),
          F.functor.map (eqToHom h) = eqToHom (congrArg F.functor.obj h) := by
        intro A B h
        cases h
        simp
      simp [G, hmap]
      erw [hmap (e.symm_apply_apply X)]
      rfl
    · refine CategoryTheory.Functor.ext (fun X => e.apply_symm_apply X) (fun X Y f => ?_)
      simp [G]
