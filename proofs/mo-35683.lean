import OMAStatements.S_mo_35683
import Mathlib

-- Credit: @pankajarm

open CategoryTheory

theorem OMA.groth_cocart_aux (C : Type) [Category.{0} C] (F : C ⥤ Cat.{0, 0})
    (X : Grothendieck F) (c' : C) (f : X.base ⟶ c') :
    let Y : Grothendieck F := ⟨c', (F.map f).toFunctor.obj X.fiber⟩
    let φ : X ⟶ Y := ⟨f, 𝟙 ((F.map f).toFunctor.obj X.fiber)⟩
    (Grothendieck.forget F).map φ = f ∧
    ∀ (Z : Grothendieck F) (u : X ⟶ Z) (h : c' ⟶ Z.base),
      f ≫ h = u.base →
      ∃! v : Y ⟶ Z, (Grothendieck.forget F).map v = h ∧ φ ≫ v = u := by
  intro Y φ
  refine ⟨rfl, ?_⟩
  intro Z u h hfu
  have e : (F.map h).toFunctor.obj Y.fiber = (F.map u.base).toFunctor.obj X.fiber := by
    rw [← hfu]; simp [Y]
  let v : Y ⟶ Z := ⟨h, eqToHom e ≫ u.fiber⟩
  refine ⟨v, ⟨rfl, ?_⟩, ?_⟩
  · refine Grothendieck.ext _ _ hfu ?_
    simp only [v, Grothendieck.comp_fiber]
    have hφ : φ.fiber = 𝟙 _ := rfl
    rw [hφ, CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans_assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
  · rintro v' ⟨hv'1, hv'2⟩
    have hb : v'.base = h := hv'1
    refine Grothendieck.ext _ _ hb ?_
    subst hv'2
    subst hb
    simp only [v, Grothendieck.comp_fiber]
    have hφ : φ.fiber = 𝟙 _ := rfl
    rw [hφ, CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  
theorem OMA.solution : type_of% @OMA.S_mo_35683.main :=
  fun C _ F X c' f => OMA.groth_cocart_aux C F X c' f
