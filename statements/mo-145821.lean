import Mathlib

/-!
# Points of the big étale topos

Source: https://mathoverflow.net/questions/145821

Question 1 asks whether the big étale topos of a scheme `X` has enough points.
The claim is that it does for every scheme `X`. Its site consists of schemes over
`X`, with étale covering families.

Question 2 asks whether points on a site with enough points determine the covering
sieves. The criterion is that for each point `A`, every element of `A(U)` lifts
along some arrow `V ⟶ U` of the sieve. We also exhibit a site with enough points
where the weaker test in the question, based on nonemptiness alone, fails.
-/

namespace OMA.S_mo_145821

open AlgebraicGeometry CategoryTheory

universe u v

/-- Every element at the target lifts along an arrow of the sieve. -/
def PointLifting {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {U : C} (S : Sieve U) (A : J.Point.{max u v}) : Prop :=
  ∀ x : A.fiber.obj U, ∃ (V : C) (f : V ⟶ U), S f ∧
    ∃ y : A.fiber.obj V, A.fiber.map f y = x

/-- If the target has an element, some source in the sieve has an element. -/
def PointNonempty {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {U : C} (S : Sieve U) (A : J.Point.{max u v}) : Prop :=
  Nonempty (A.fiber.obj U) → ∃ (V : C) (f : V ⟶ U), S f ∧ Nonempty (A.fiber.obj V)

theorem main :
    (∀ X : Scheme.{u}, (Scheme.etaleTopology.over X).HasEnoughPoints.{u + 1}) ∧
    (∀ (C : Type u) [Category.{v} C] (J : GrothendieckTopology C)
      [J.HasEnoughPoints.{max u v}] (U : C) (S : Sieve U),
        S ∈ J U ↔ ∀ A : J.Point.{max u v}, PointLifting S A) ∧
    (∃ (C : Type 1) (_ : Category.{0} C) (J : GrothendieckTopology C) (U : C) (S : Sieve U),
      J.HasEnoughPoints.{1} ∧ S ∉ J U ∧ ∀ A : J.Point.{1}, PointNonempty S A) := by
  sorry

end OMA.S_mo_145821
