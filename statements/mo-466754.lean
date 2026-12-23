import Mathlib

/-!
# Eilenberg–Moore categories of relative monads on functors between topoi

Source: https://mathoverflow.net/questions/466754

We formalize the proposed sufficient condition involving an ordinary right
adjoint. If C and D are elementary topoi, J : C ⥤ D is any functor, and
T : C ⥤ D carries a monad structure relative to J, does the existence of a
right adjoint to T imply that its Eilenberg–Moore category is an elementary
topos? The universally quantified implication uses locally small categories
in the size of Set and its presheaf categories. The algebra and algebra map laws are those of Definition 2.11 in
Monads need not be endofunctors (https://arxiv.org/abs/1412.7148).
-/

namespace OMA.S_mo_466754

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

def IsElementaryTopos (C : Type u) [Category.{v} C] : Prop :=
  HasFiniteLimits C ∧ HasSubobjectClassifier C ∧
    ∃ products : CartesianMonoidalCategory C,
      letI := products
      Nonempty (MonoidalClosed C)

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- A relative monad, with its induced action on morphisms recorded by map_eq. -/
structure RelativeMonad (J T : C ⥤ D) where
  unit (X : C) : J.obj X ⟶ T.obj X
  extend {X Y : C} (f : J.obj X ⟶ T.obj Y) : T.obj X ⟶ T.obj Y
  extend_unit (X : C) : extend (unit X) = 𝟙 (T.obj X)
  unit_extend {X Y : C} (f : J.obj X ⟶ T.obj Y) : unit X ≫ extend f = f
  extend_comp {X Y Z : C} (f : J.obj X ⟶ T.obj Y) (g : J.obj Y ⟶ T.obj Z) :
    extend (f ≫ extend g) = extend f ≫ extend g
  map_eq {X Y : C} (f : X ⟶ Y) : extend (J.map f ≫ unit Y) = T.map f

namespace RelativeMonad

variable {J T : C ⥤ D} (M : RelativeMonad J T)

structure Algebra where
  carrier : D
  action {X : C} (f : J.obj X ⟶ carrier) : T.obj X ⟶ carrier
  unit_action {X : C} (f : J.obj X ⟶ carrier) : M.unit X ≫ action f = f
  action_comp {X Y : C} (f : J.obj X ⟶ T.obj Y) (g : J.obj Y ⟶ carrier) :
    action (f ≫ action g) = M.extend f ≫ action g

def AlgebraHom (A B : M.Algebra) :=
  {g : A.carrier ⟶ B.carrier //
    ∀ (X : C) (f : J.obj X ⟶ A.carrier), A.action f ≫ g = B.action (f ≫ g)}

instance : Category M.Algebra where
  Hom := AlgebraHom M
  id A := ⟨𝟙 A.carrier, by simp⟩
  comp f g := ⟨f.val ≫ g.val, by
    intro X k
    rw [← Category.assoc, f.property, g.property, Category.assoc]⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

end RelativeMonad

theorem main :
    ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
      (J T : C ⥤ D) (M : RelativeMonad J T),
      IsElementaryTopos C → IsElementaryTopos D → T.IsLeftAdjoint →
        IsElementaryTopos M.Algebra := by sorry

end OMA.S_mo_466754
