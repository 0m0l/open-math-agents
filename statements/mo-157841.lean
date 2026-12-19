import Mathlib

open CategoryTheory TopologicalSpace

namespace OMA.S_mo_157841

universe u

/-- Objects are unital separable complex C*-algebras. -/
structure SepCStar where
  carrier : Type u
  [algebra : CStarAlgebra carrier]
  [separable : SeparableSpace carrier]

instance : CoeSort SepCStar.{u} (Type u) := ⟨SepCStar.carrier⟩
instance (A : SepCStar) : CStarAlgebra A := A.algebra
instance (A : SepCStar) : SeparableSpace A := A.separable

/-- Morphisms are unital complex *-algebra homomorphisms. -/
instance : Category SepCStar.{u} where
  Hom A B := A →⋆ₐ[ℂ] B
  id A := StarAlgHom.id ℂ A
  comp f g := g.comp f

/-- The actual Vietoris space of nonempty compact subsets of the character space. -/
abbrev Hyperspace (A : SepCStar) :=
  C(NonemptyCompacts (WeakDual.characterSpace ℂ A), ℂ)

/-- The map on hyperspace algebras is pullback along direct image of compact sets
under the contravariant map on character spaces. -/
noncomputable def hyperspaceMap {A B : SepCStar} (f : A ⟶ B) :
    Hyperspace A →⋆ₐ[ℂ] Hyperspace B :=
  let g := WeakDual.CharacterSpace.compContinuousMap (show A →⋆ₐ[ℂ] B from f)
  (⟨NonemptyCompacts.map g g.continuous, g.continuous.nonemptyCompacts_map⟩ :
    C(NonemptyCompacts (WeakDual.characterSpace ℂ B),
      NonemptyCompacts (WeakDual.characterSpace ℂ A))).compStarAlgHom' ℂ ℂ

/-- Main question of MathOverflow 157841. The Vietoris hyperspace functor on
commutative unital separable C*-algebras admits an endofunctor extension to all
unital separable C*-algebras. We additionally require a natural surjection
from the extended object to its original algebra. -/
theorem main :
    ∃ (F : SepCStar.{u} ⥤ SepCStar.{u}) (ε : F ⟶ 𝟭 SepCStar.{u})
      (θ : ∀ A : SepCStar.{u}, (∀ a b : A, a * b = b * a) →
        (F.obj A ≃⋆ₐ[ℂ] Hyperspace A)),
      (∀ A, Function.Surjective (show F.obj A →⋆ₐ[ℂ] A from ε.app A)) ∧
      ∀ (A B : SepCStar.{u}) (f : A ⟶ B)
        (hA : ∀ a b : A, a * b = b * a) (hB : ∀ a b : B, a * b = b * a)
        (x : F.obj A),
        θ B hB ((show F.obj A →⋆ₐ[ℂ] F.obj B from F.map f) x) =
          hyperspaceMap f (θ A hA x) := by
  sorry

end OMA.S_mo_157841
