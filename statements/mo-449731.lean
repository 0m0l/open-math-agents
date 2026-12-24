import Mathlib

/-!
# Forgetting the chosen cleavage of a fibration

Source: https://mathoverflow.net/questions/449731

The question compares all Cartesian functors over a base with those that preserve chosen
cleavages. The author asks in the comments whether the forgetful functor fails to be full.
The statement asks for two fibrations with cleavages and a Cartesian functor over their
base that fails to preserve one chosen lift.

Formalization notes:
* `BasedCategory B` is a category with a projection to `B`. `BasedFunctor X Y` is a
  functor whose triangle with the projections commutes.
* A cleavage chooses a strongly Cartesian lift for every base arrow and prescribed
  target. In a fibration this is equivalent to choosing Cartesian lifts.
* `Arrow.mk` compares both the endpoints and the morphism. The `eqToHom` changes the
  type of the base arrow using the equality from the commuting triangle.
* Small categories suffice to witness the failure of fullness.
-/

open CategoryTheory

namespace OMA.S_mo_449731

/-- A chosen lift of a base arrow with a prescribed target. -/
structure CartesianLift {B : Cat.{0, 0}} (X : BasedCategory.{0, 0} B)
    (a : X.obj) {b : B} (f : b ⟶ X.p.obj a) where
  source : X.obj
  hom : source ⟶ a
  isCartesian : X.p.IsStronglyCartesian f hom

/-- A choice of Cartesian lifts. -/
def Cleavage {B : Cat.{0, 0}} (X : BasedCategory.{0, 0} B) :=
  ∀ (a : X.obj) (b : B) (f : b ⟶ X.p.obj a), CartesianLift X a f

theorem main : ∃ (B : Cat.{0, 0}) (X Y : BasedCategory.{0, 0} B)
    (K : Cleavage X) (K' : Cleavage Y) (F : BasedFunctor X Y),
    X.p.IsFibered ∧ Y.p.IsFibered ∧
    (∀ (a a' : X.obj) (b b' : B) (f : b ⟶ b') (g : a ⟶ a'),
      X.p.IsCartesian f g → Y.p.IsCartesian f (F.map g)) ∧
    ∃ (a : X.obj) (b : B) (f : b ⟶ X.p.obj a),
      Arrow.mk (F.map (K a b f).hom) ≠
        Arrow.mk (K' (F.obj a) b (f ≫ eqToHom (F.w_obj a).symm)).hom := by
  sorry

end OMA.S_mo_449731
