import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
import Mathlib.Algebra.Category.Grp.Basic

namespace OMA.S_mo_297624

open CategoryTheory

universe u v

/-- The restricted Yoneda functor `C ⥤ (P.FullSubcategoryᵒᵖ ⥤ Type v)` associated to a full
subcategory `P : ObjectProperty C`, sending `c` to `g ↦ Hom_C(g, c)`. -/
def restrictedYoneda {C : Type u} [Category.{v} C] (P : ObjectProperty C) :
    C ⥤ (P.FullSubcategoryᵒᵖ ⥤ Type v) :=
  yoneda ⋙ (Functor.whiskeringLeft P.FullSubcategoryᵒᵖ Cᵒᵖ (Type v)).obj P.ι.op

/-- A full subcategory `P` is a generator if its restricted Yoneda functor is faithful. -/
def IsGenerator {C : Type u} [Category.{v} C] (P : ObjectProperty C) : Prop :=
  (restrictedYoneda P).Faithful

/-- A full subcategory `P` is a strong generator if its restricted Yoneda functor is faithful
and conservative (reflects isomorphisms). -/
def IsStrongGenerator {C : Type u} [Category.{v} C] (P : ObjectProperty C) : Prop :=
  (restrictedYoneda P).Faithful ∧ (restrictedYoneda P).ReflectsIsomorphisms

/-- A full subcategory `P` is a dense generator if its restricted Yoneda functor is fully faithful. -/
def IsDenseGenerator {C : Type u} [Category.{v} C] (P : ObjectProperty C) : Prop :=
  (restrictedYoneda P).Full ∧ (restrictedYoneda P).Faithful

/-- The full subcategory of `AddCommGrpCat.{0}` spanned by the single object `ℤ`. -/
def singletonInt : ObjectProperty AddCommGrpCat.{0} :=
  fun A => A = AddCommGrpCat.of ℤ

/--
Hierarchy of generators and non-density of `ℤ` in `Ab` (MathOverflow 297624):
1. For any locally small category `C` and full subcategory `P`, every dense generator is a
   strong generator, and every strong generator is a generator.
2. In the category `Ab = AddCommGrpCat.{0}` of abelian groups, the full subcategory `{ℤ}` is
   a strong generator, yet fails to be dense.
-/
theorem main :
    (∀ (C : Type 1) [Category.{0} C] (P : ObjectProperty C),
      (IsDenseGenerator P → IsStrongGenerator P) ∧
      (IsStrongGenerator P → IsGenerator P)) ∧
    IsStrongGenerator singletonInt ∧
    ¬ IsDenseGenerator singletonInt := by
  sorry

end OMA.S_mo_297624
