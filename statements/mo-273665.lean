import Mathlib
/-! # Is every right derived value a value of the original functor?
Source: https://mathoverflow.net/questions/273665
A sufficient condition is that every object of the source is injective.
-/
namespace OMA.S_mo_273665
open CategoryTheory CategoryTheory.Limits
universe v u v' u'
theorem main : (∀ (A : Type u) (B : Type u') [Category.{v} A] [Category.{v'} B]
    [Abelian A] [Abelian B] [HasInjectiveResolutions A]
    [∀ X : A, Injective X],
    ∀ (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] (M : A) (i : ℕ),
      ∃ N : A, Nonempty ((F.rightDerived i).obj M ≅ F.obj N)) := by sorry
end OMA.S_mo_273665
