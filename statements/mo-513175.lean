import Mathlib

/-!
Source: https://mathoverflow.net/questions/513175

We formalize the sufficiency claim from Danilov that the question tests. Let
`U` be affine and `R` quasi-affine. Suppose `R → U × U` is a monomorphism
whose two projections define an equivalence relation on `T`-points for
every test scheme `T`. If the projections are Zariski-local isomorphisms,
then the étale sheaf quotient is a scheme. In terms of its presentation,
this says there is a scheme `X` and a surjective étale morphism `q : U → X`
such that `R`, with its given projections, is the pullback `U ×_X U`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_513175

universe u

/-- The relation on maps from a test scheme induced by the two projections. -/
def Rel {R U T : Scheme.{u}} (p₁ p₂ : R ⟶ U) (a b : T ⟶ U) : Prop :=
  ∃ r : T ⟶ R, r ≫ p₁ = a ∧ r ≫ p₂ = b

theorem main :
    ∀ (U R : Scheme.{u}) (p₁ p₂ : R ⟶ U),
    IsAffine U → R.IsQuasiAffine → Mono (prod.lift p₁ p₂) →
    (∀ T : Scheme.{u}, Equivalence (Rel (T := T) p₁ p₂)) →
    IsLocalIso p₁ → IsLocalIso p₂ →
    ∃ (X : Scheme.{u}) (q : U ⟶ X), Surjective q ∧ Etale q ∧ IsPullback p₁ p₂ q q := by sorry

end OMA.S_mo_513175
