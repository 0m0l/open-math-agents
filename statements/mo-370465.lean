import Mathlib

/-!
# The quotient sheaf of a finite étale presentation

Source: https://mathoverflow.net/questions/370465
Credit: @kent234535

This answers the explicit second question, whether Y is the quotient of X
by the relation R = X ×_Y X. The quotient is taken among fppf sheaves on
schemes. Pulling f back along a test scheme T over Y gives a finite
surjective étale scheme U over T. Requiring U to represent that pullback is
expressed below by its universal property on all test schemes. This is the
usual finite surjective étale hypothesis on a morphism from a scheme to an
algebraic space, in its sheaf description.

The pullback projection U → T gives an fppf covering on which the given
section of Y lifts to X. This makes f an effective epimorphism of sheaves,
so the coequalizer of the two projections of R is Y. This addresses the
quotient question independently of whether the quotient is a scheme.
-/

namespace OMA.S_mo_370465

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

abbrev SiteSheaf := Sheaf Scheme.fppfTopology.{u} (Type (u+1))

abbrev represented (X : Scheme.{u}) : SiteSheaf :=
  Scheme.fppfTopology.uliftYoneda.{u+1}.obj X

/-- Each scheme base change of f is represented by a finite surjective étale scheme map. -/
def FiniteEtaleCover {X : Scheme.{u}} {Y : SiteSheaf}
    (f : represented X ⟶ Y) : Prop :=
  ∀ (T : Scheme.{u}) (s : Y.obj.obj (op T)),
    ∃ (U : Scheme.{u}) (g : U ⟶ T) (lift : U ⟶ X),
      IsFinite g ∧ Etale g ∧ Function.Surjective g ∧
      f.hom.app (op U) ⟨lift⟩ = Y.obj.map g.op s ∧
      ∀ (V : Scheme.{u}) (a : V ⟶ T) (b : V ⟶ X),
        f.hom.app (op V) ⟨b⟩ = Y.obj.map a.op s →
        ∃! j : V ⟶ U, j ≫ g = a ∧ j ≫ lift = b

theorem main : ∀ (X : Scheme.{u}) (Y : SiteSheaf) (f : represented X ⟶ Y),
    FiniteEtaleCover f →
    Nonempty (IsColimit (Cofork.ofπ f (pullback.condition (f := f) (g := f)))) := by
  sorry

end OMA.S_mo_370465
