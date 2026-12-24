import Mathlib

/-!
# Good reduction of abelian varieties over valuation rings via coverings

Source: https://mathoverflow.net/questions/307623
Credit: @qadmium
An abelian variety over a field is a smooth proper commutative group scheme
with geometrically connected fibers (Stacks Project, §39.9, Tag 0BF9).
Good reduction means extension as an abelian scheme over the given ring.
The map from the generic fiber is a morphism of schemes over K, with
surjectivity on the underlying spaces. No discreteness or rank bound is imposed.
-/

namespace OMA.S_mo_307623

open AlgebraicGeometry CategoryTheory

universe u

def AbelianOver {S : Scheme.{u}} (A : CommGrp (Over S)) : Prop :=
  Smooth A.X.hom ∧ IsProper A.X.hom ∧ GeometricallyConnected A.X.hom

theorem main :
    ∀ (R K : Type u) [CommRing R] [IsDomain R] [ValuationRing R]
      [Field K] [Algebra R K] [IsFractionRing R K],
      let genericFiber := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))
      ∀ (A : CommGrp (Over (Spec (CommRingCat.of K)))), AbelianOver A →
        (∃ X : Over (Spec (CommRingCat.of R)), Smooth X.hom ∧ IsProper X.hom ∧
          ∃ f : genericFiber.obj X ⟶ A.X, AlgebraicGeometry.Surjective f.left) →
        ∃ B : CommGrp (Over (Spec (CommRingCat.of R))), AbelianOver B ∧
          Nonempty (genericFiber.mapCommGrp.obj B ≅ A) := by
  sorry

end OMA.S_mo_307623
