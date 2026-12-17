import Mathlib

/-!
Source: https://mathoverflow.net/questions/415860

The question asks if monadic functors form the right class of a
factorization system and what universal property the canonical
codensity-monad factorization has. It also asks about the density dual.

The first conclusion denies even a right lifting class for all monadic
functors in the category of categories. The other conclusions work over
a fixed codomain. A lift to an Eilenberg–Moore category with the
underlying functor fixed is represented by its natural family of
algebra structures. Restriction along the canonical codensity lift is
a bijection from such lifts of the algebra forgetful functor to lifts
of the original functor. The density conclusion is the coalgebra dual.
The given codensity monad or density comonad carries the universal Kan
map as its canonical action or coaction.

The MathOverflow answer (Simon Henry) gives the universal property over
a fixed codomain using monad actions. In the comments the asker notes
that monadic functors are not closed under composition, which blocks a
factorization system. The dual argument is not written out there.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_415860

open CategoryTheory

universe u v u' v'

def MonadicClass : MorphismProperty Cat.{0, 1} :=
  fun _ _ f => Nonempty (MonadicRightAdjoint f.toFunctor)

section

variable {A : Type u'} {B : Type u} [Category.{v'} A] [Category.{v} B]

structure Action (T : CategoryTheory.Monad B) (F : A ⥤ B) where
  α : F ⋙ T.toFunctor ⟶ F
  unit : ∀ X, T.η.app (F.obj X) ≫ α.app X = 𝟙 (F.obj X)
  mult : ∀ X, T.μ.app (F.obj X) ≫ α.app X = T.map (α.app X) ≫ α.app X

def algebraLift {T : CategoryTheory.Monad B} {F : A ⥤ B} (a : Action T F) :
    A ⥤ T.Algebra where
  obj X := ⟨F.obj X, a.α.app X, a.unit X, a.mult X⟩
  map f := ⟨F.map f, a.α.naturality f⟩
  map_id X := CategoryTheory.Monad.Algebra.Hom.ext (F.map_id X)
  map_comp f g := CategoryTheory.Monad.Algebra.Hom.ext (F.map_comp f g)

def restrictAction {T S : CategoryTheory.Monad B} {F : A ⥤ B}
    (a : Action T F) (c : Action S T.forget) : Action S F where
  α :=
    { app := fun X => c.α.app ((algebraLift a).obj X)
      naturality := fun _ _ f => c.α.naturality ((algebraLift a).map f) }
  unit X := c.unit ((algebraLift a).obj X)
  mult X := c.mult ((algebraLift a).obj X)

structure Coaction (T : Comonad B) (F : A ⥤ B) where
  α : F ⟶ F ⋙ T.toFunctor
  counit : ∀ X, α.app X ≫ T.ε.app (F.obj X) = 𝟙 (F.obj X)
  comult : ∀ X, α.app X ≫ T.δ.app (F.obj X) = α.app X ≫ T.map (α.app X)

def coalgebraLift {T : Comonad B} {F : A ⥤ B} (a : Coaction T F) :
    A ⥤ T.Coalgebra where
  obj X := ⟨F.obj X, a.α.app X, a.counit X, a.comult X⟩
  map f := ⟨F.map f, (a.α.naturality f).symm⟩
  map_id X := Comonad.Coalgebra.Hom.ext (F.map_id X)
  map_comp f g := Comonad.Coalgebra.Hom.ext (F.map_comp f g)

def restrictCoaction {T S : Comonad B} {F : A ⥤ B}
    (a : Coaction T F) (c : Coaction S T.forget) : Coaction S F where
  α :=
    { app := fun X => c.α.app ((coalgebraLift a).obj X)
      naturality := fun _ _ f => c.α.naturality ((coalgebraLift a).map f) }
  counit X := c.counit ((coalgebraLift a).obj X)
  comult X := c.comult ((coalgebraLift a).obj X)

end

theorem main :
    (¬ ∃ L : MorphismProperty Cat.{0, 1}, L.rlp = MonadicClass) ∧
    (∀ (A : Type u') (B : Type u) [Category.{v'} A] [Category.{v} B]
      (F : A ⥤ B) (T : CategoryTheory.Monad B) (a : Action T F),
      T.toFunctor.IsRightKanExtension a.α →
        ∀ S : CategoryTheory.Monad B, Function.Bijective (restrictAction (S := S) a)) ∧
    (∀ (A : Type u') (B : Type u) [Category.{v'} A] [Category.{v} B]
      (F : A ⥤ B) (T : Comonad B) (a : Coaction T F),
      T.toFunctor.IsLeftKanExtension a.α →
        ∀ S : Comonad B, Function.Bijective (restrictCoaction (S := S) a)) := by
  sorry

end OMA.S_mo_415860
