import OMAStatements.S_mo_432534

open CategoryTheory

namespace SliceProof

variable {C : Type} [SmallCategory C] {c d : C}

private lemma obj_eq (X : Over d) {Y : C} (f : Y ⟶ d) (e : X.left = Y)
    (h : X.hom = eqToHom e ≫ f) : X = Over.mk f := by
  subst Y
  simp at h
  subst f
  rfl

private def recover (H : {F : Over c ⥤ Over d // F ⋙ Over.forget d = Over.forget c}) :
    c ⟶ d :=
  eqToHom (Functor.congr_obj H.property (Over.mk (𝟙 c))).symm ≫
    (H.val.obj (Over.mk (𝟙 c))).hom

end SliceProof

open SliceProof

theorem OMA.solution : type_of% @OMA.S_mo_432534.main := by
  intro C inst c d
  constructor
  · intro f g h
    have a := congrArg (recover (c := c) (d := d)) h
    change 𝟙 c ≫ 𝟙 c ≫ f = 𝟙 c ≫ 𝟙 c ≫ g at a
    simpa using a
  · rintro ⟨H, h⟩
    let f : c ⟶ d := recover ⟨H, h⟩
    refine ⟨f, Subtype.ext ?_⟩
    change Over.map f = H
    symm
    have ho : ∀ X, H.obj X = (Over.map f).obj X := by
      intro X
      apply obj_eq (H.obj X) (X.hom ≫ f) (Functor.congr_obj h X)
      let u : X ⟶ Over.mk (𝟙 c) := Over.homMk X.hom (Category.comp_id _)
      have a := Functor.congr_hom h u
      rw [← Over.w (H.map u)]
      change (H.map u).left = eqToHom (Functor.congr_obj h X) ≫ X.hom ≫
        eqToHom (Functor.congr_obj h (Over.mk (𝟙 c))).symm at a
      rw [a]
      erw [Category.assoc, Category.assoc]
      rfl
    refine Functor.ext ho ?_
    intro X Y u
    apply Over.OverMorphism.ext
    change (H ⋙ Over.forget d).map u = (Over.forget d).map
      (eqToHom (ho X) ≫ (Over.map f).map u ≫ eqToHom (ho Y).symm)
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom h u
