import Mathlib
/-! # Simple Question about Category theory
Source: https://mathoverflow.net/questions/63172
A precise test-object analogue of convergence: a cone is a limit if and only if
all covariant representable functors send it to a limit of sets. This does not
assert that a Grothendieck topology is required on the category.
-/
namespace OMA.S_mo_63172
open CategoryTheory CategoryTheory.Limits
universe v u w t
theorem main : ∀ {C : Type u} [Category.{v} C] {J : Type w} [Category.{t} J]
    (F : J ⥤ C) (c : Cone F),
    Nonempty (IsLimit c) ↔ ∀ X : C,
      Nonempty (IsLimit ((coyoneda.obj (Opposite.op X)).mapCone c)) := by sorry
end OMA.S_mo_63172
