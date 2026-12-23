import OMAStatements.S_mo_370486
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_370486.main := by
  intro I C D _ _ _ J _ F G η hη X
  haveI : ∀ i, IsIso (η.app (J.obj i)) := hη
  have hnat : ∀ (α : (Functor.const C).obj X ⟶ F) {a b : C} (f : a ⟶ b),
      α.app b = α.app a ≫ F.map f := by
    intro α a b f
    have := α.naturality f
    simpa using this
  have hnatG : ∀ (α : (Functor.const C).obj X ⟶ G) {a b : C} (f : a ⟶ b),
      α.app b = α.app a ≫ G.map f := by
    intro α a b f
    have := α.naturality f
    simpa using this
  constructor
  · intro α β h
    ext c
    let f := Functor.Initial.homToLift J c
    rw [hnat α f, hnat β f]
    have h1 := congrArg (fun t => t.app (J.obj (Functor.Initial.lift J c))) h
    simp only [NatTrans.comp_app] at h1
    rw [(cancel_mono (η.app _)).mp h1]
  · intro γ
    let c' : Limits.Cone (J ⋙ F) :=
      { pt := X
        π :=
          { app := fun i => γ.app (J.obj i) ≫ inv (η.app (J.obj i))
            naturality := by
              intro i i' g
              simp only [Functor.const_obj_obj, Functor.comp_obj, Functor.const_obj_map,
                Category.id_comp, Functor.comp_map, Category.assoc]
              rw [hnatG γ (J.map g), Category.assoc]
              congr 1
              rw [IsIso.eq_inv_comp, ← Category.assoc, ← η.naturality, Category.assoc,
                IsIso.hom_inv_id, Category.comp_id] } }
    refine ⟨(Functor.Initial.extendCone.obj c').π, ?_⟩
    ext c
    show (Functor.Initial.extendCone.obj c').π.app c ≫ η.app c = γ.app c
    rw [Functor.Initial.extendCone_obj_π_app' c' (Functor.Initial.homToLift J c)]
    have key : ((γ.app (J.obj (Functor.Initial.lift J c)) ≫
        inv (η.app (J.obj (Functor.Initial.lift J c)))) ≫ F.map (Functor.Initial.homToLift J c)) ≫
          η.app c = γ.app c := by
      rw [Category.assoc, Category.assoc, η.naturality, IsIso.inv_hom_id_assoc]
      exact (hnatG γ (Functor.Initial.homToLift J c)).symm
    simp only [c']
    exact key
