import Mathlib

/-!
# Comparison functor to discrete descent data preserves compact objects

Source: https://mathoverflow.net/q/474757 (question body, remark that in the
discrete setting the comparison functor from `A`-modules to descent data for a
ring homomorphism `φ : A → B` preserves compact objects, unlike in the derived
setting).

Formalization notes:
- `A` and `B` are commutative rings (`CommRingCat.{u}`) and `φ : A ⟶ B` is a
  ring homomorphism.
- `ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ.hom` is the extension/restriction
  of scalars adjunction `(B ⊗_A -) ⊣ restrictScalars φ.hom`, whose induced
  comonad `G` on `ModuleCat.{u} B` has Eilenberg-Moore coalgebra category
  `G.Coalgebra`, equivalent to the category of descent data `Desc(φ)` for `φ`,
  with comparison functor `Comonad.comparison adj : ModuleCat.{u} A ⥤ G.Coalgebra`.
- Compact objects (objects whose corepresentable functor `Hom(X, -)` preserves
  all small filtered colimits) are formalized as `CategoryTheory.IsFinitelyPresentable.{u}`.
- What is not stated: the derived-setting failure (ring spectra) and the
  equivalence between descent morphisms, effective descent morphisms, and pure
  ring homomorphisms.

Credit: @yhay81
-/

open CategoryTheory

universe u

namespace OMA.S_mo_474757

theorem main : ∀ (A B : CommRingCat.{u}) (φ : A ⟶ B) (M : ModuleCat.{u} A), IsFinitelyPresentable.{u} M → IsFinitelyPresentable.{u} ((Comonad.comparison (ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ.hom)).obj M) := by sorry

end OMA.S_mo_474757
