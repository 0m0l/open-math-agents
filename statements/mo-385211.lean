import Mathlib

/-!
# Foundational question: to nonunitial commutative rings correspond to schemes?

Source: https://mathoverflow.net/questions/385211
Credit: @marcusbuffett
-/

namespace OMA.S_mo_385211

open scoped BigOperators

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- Commutative rings with no distinguished unit, and maps that preserve addition
and multiplication. -/
structure UnitlessCommRing where
  carrier : Type u
  [ring : NonUnitalCommRing carrier]

instance (R : UnitlessCommRing) : NonUnitalCommRing R.carrier := R.ring

instance : Category UnitlessCommRing where
  Hom R S := R.carrier →ₙ+* S.carrier
  id R := NonUnitalRingHom.id R.carrier
  comp f g := g.comp f

/-- There is no duality between all schemes and commutative unitless rings
with the usual unitless ring homomorphisms. -/
theorem main : ¬ Nonempty (Scheme.{u} ≌ UnitlessCommRingᵒᵖ) := by sorry

end OMA.S_mo_385211
