import Mathlib

/-!
# A Zariski's Main Theorem for affine morphisms

Source: https://mathoverflow.net/questions/478835 (Hyung, 14 September 2024)
Credit: @sobrien032

Let $f: X\to Y$ be a birational affine surjective morphism with geometrically connected
fibers between smooth $\mathbf{C}$-varieties.

Question: Is $f$ an isomorphism?

Is this still true without the properness assumption?

`main` states the affirmative answer. Jason Starr gave the codimension-one extension
argument in a comment on the question.

Conventions:
* A variety is an integral separated scheme of finite type over the base field. The
  structure maps `sX` and `sY` go to the spectrum of the complex numbers. `ULift` puts the
  same field in the universe of the schemes. Algebraic `Smooth` implies
  `LocallyOfFiniteType`, which together with `QuasiCompact` gives finite type.
* The equality `f ≫ sY = sX` makes `f` a morphism over the base. An isomorphism of the
  underlying schemes over the base has its inverse over the base as well.
* For integral schemes, `IsBirationalMorphism` says that `f` sends the generic point to
  the generic point and induces an isomorphism on their stalks, i.e. their function
  fields. The predicate refers to the given morphism.
* `IsAffineHom` means each affine open of the target has affine preimage. `Surjective`
  means surjectivity on scheme points. `GeometricallyConnected` is Mathlib's
  geometric connectedness of the fibers, including after extensions of residue fields.
  Surjectivity is included explicitly as in the question.
* The observation about the proper case motivates the question. Both interrogative
  sentences ask whether the displayed hypotheses already force `f` to be an isomorphism.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace OMA.S_mo_478835

/-- Birationality of a morphism of integral schemes, expressed on function fields. -/
def IsBirationalMorphism {X Y : Scheme} (f : X ⟶ Y) : Prop :=
  ∃ x : X, IsGenericPoint x Set.univ ∧ IsGenericPoint (f x) Set.univ ∧ IsIso (f.stalkMap x)

/-- The morphism in the question is an isomorphism. -/
theorem main :
    ∀ (X Y : Scheme.{u}) [IsIntegral X] [IsIntegral Y]
      (sX : X ⟶ Spec (CommRingCat.of (ULift.{u} ℂ)))
      (sY : Y ⟶ Spec (CommRingCat.of (ULift.{u} ℂ)))
      [Smooth sX] [Smooth sY] [IsSeparated sX] [IsSeparated sY]
      [QuasiCompact sX] [QuasiCompact sY]
      (f : X ⟶ Y), f ≫ sY = sX → IsBirationalMorphism f →
      IsAffineHom f → Surjective f → GeometricallyConnected f → IsIso f := by
  sorry

end OMA.S_mo_478835
