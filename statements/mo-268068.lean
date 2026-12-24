import Mathlib

/-!
Source: https://mathoverflow.net/questions/268068

For a diagram of categories indexed by a small category `J` and any target category
`D`, functors from the join-union of the diagram to `D` form a category equivalent
to the category of sections for the diagram of functor categories `Fun(C_j, D)`.
The join-union uses objects tagged by their index and arrows `(f, h)` with
`f : i ⟶ j` and `h : C(f)(X) ⟶ Y`. The functor categories form a diagram over
`Jᵒᵖ` by precomposition. A section is written as a family of functors `T_j` with
coherent natural transformations `T_i ⟶ C(f) ⋙ T_j`. Its morphisms are families of
natural transformations commuting with these structure maps.
-/

open CategoryTheory

namespace OMA.S_mo_268068

universe u v w x y

variable {J : Type u} [SmallCategory J] (C : J ⥤ Cat.{v, w})
variable (D : Type x) [Category.{y} D]

/-- Sections of the diagram of functor categories, expressed in fiber coordinates. -/
structure SectionFamily where
  fib (j : J) : C.obj j ⥤ D
  hom {i j : J} (f : i ⟶ j) : fib i ⟶ (C.map f).toFunctor ⋙ fib j
  hom_id (j : J) : hom (𝟙 j) =
    eqToHom (congrArg (fun K : C.obj j ⟶ C.obj j => K.toFunctor ⋙ fib j) (C.map_id j)).symm
  hom_comp (i j k : J) (f : i ⟶ j) (g : j ⟶ k) :
    hom (f ≫ g) = hom f ≫ Functor.whiskerLeft (C.map f).toFunctor (hom g) ≫
      eqToHom (by simp only [Functor.map_comp]; rfl)

variable {C D}

/-- A morphism of sections, with all components over identity arrows in the base. -/
structure SectionHom (S T : SectionFamily C D) where
  app (j : J) : S.fib j ⟶ T.fib j
  comm {i j : J} (f : i ⟶ j) :
    S.hom f ≫ Functor.whiskerLeft (C.map f).toFunctor (app j) = app i ≫ T.hom f

instance : Category (SectionFamily C D) := by
  have hom_ext {S T : SectionFamily C D} {a b : SectionHom S T}
      (h : a.app = b.app) : a = b := by
    cases a
    cases b
    cases h
    rfl
  exact
    { Hom := SectionHom
      id := fun S => ⟨fun j => 𝟙 (S.fib j), fun f => by ext; simp⟩
      comp := fun a b => ⟨fun j => a.app j ≫ b.app j, fun f => by
        rw [Functor.whiskerLeft_comp, ← Category.assoc, a.comm, Category.assoc,
          b.comm, ← Category.assoc]⟩
      id_comp := fun a => by apply hom_ext; funext j; simp
      comp_id := fun a => by apply hom_ext; funext j; simp
      assoc := fun a b c => by apply hom_ext; funext j; simp [Category.assoc] }

theorem main :
    ∀ (J : Type u) [SmallCategory J] (C : J ⥤ Cat.{v, w}) (D : Type x) [Category.{y} D],
      Nonempty ((Grothendieck C ⥤ D) ≌ SectionFamily C D) := by sorry

end OMA.S_mo_268068
