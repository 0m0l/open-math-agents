import Mathlib

/-!
# Exponentiability of Serre fibrations over compactly generated spaces

Source: https://mathoverflow.net/questions/82507 (Guillaume Brunerie, 2011-12-02; CC BY-SA).
Credit: @Toolbloxindex

"If $C\to A$ is a (Serre) fibration, is $C$ exponentiable in the category of CG spaces above $A$?" The proposition states that for every compactly generated base space and every Serre fibration to it from a compactly generated space, the corresponding object of the slice category is exponentiable.

Conventions: Mathlib's `CompactlyGenerated` uses compact Hausdorff test spaces and continuous maps, with all spaces in a common universe and no separation axiom imposed on the generated spaces. Serre fibrations have the right lifting property in `TopCat` against the bottom inclusion of the real unit cube into its cylinder for every natural dimension, including zero. The test maps are lifted to the universe of the spaces. The slice is `CategoryTheory.Over`. An object is exponentiable if its categorical product functor in the slice has a right adjoint. The product projections are natural, and Mathlib's `BinaryFan` and `IsLimit` express the product universal property at each slice object.

Not stated here: The question's background assertion that the category of compactly generated spaces is not locally cartesian closed.
-/

namespace OMA.S_mo_82507

open CategoryTheory CategoryTheory.Limits

universe u

/-- The bottom inclusion of the real unit cube of dimension `n` into its cylinder. -/
def cubeBottom (n : ℕ) :
    TopCat.of (Fin n → unitInterval) ⟶ TopCat.of ((Fin n → unitInterval) × unitInterval) :=
  TopCat.ofHom ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (0 : unitInterval)))

/-- The right lifting property of the underlying continuous map against all bottom cube inclusions. -/
def IsSerreFibration {A C : CompactlyGenerated.{u, u}} (f : C ⟶ A) : Prop :=
  ∀ n : ℕ, HasLiftingProperty (TopCat.uliftFunctor.{u, 0}.map (cubeBottom n))
    (CompactlyGenerated.compactlyGeneratedToTop.map f)

/-- A slice object is exponentiable if taking its product admits a right adjoint. -/
def IsExponentiableInSlice {A : CompactlyGenerated.{u, u}} (p : Over A) : Prop :=
  ∃ (product : Over A ⥤ Over A) (fst : product ⟶ 𝟭 (Over A))
    (snd : product ⟶ (Functor.const (Over A)).obj p),
    (∀ X : Over A, Nonempty (IsLimit (BinaryFan.mk (fst.app X) (snd.app X)))) ∧
      product.IsLeftAdjoint

theorem main : ∀ (A C : CompactlyGenerated.{u, u}) (f : C ⟶ A),
    (IsSerreFibration f → IsExponentiableInSlice (Over.mk f)) := by sorry

end OMA.S_mo_82507
