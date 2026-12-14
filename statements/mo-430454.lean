import Mathlib

/-!
# Cartier divisor not linearly equivalent to a difference of effective Cartier divisors

Source: https://mathoverflow.net/questions/430454 (Daebeom Choi, 2022-09-14; CC BY-SA).
Credit: @Toolbloxindex

I want to find an example of a Noetherian integral scheme $X$ which contains a Cartier divisor that is not linearly equivalent to a difference of two effective Cartier divisors.

Conventions: The scheme is in an arbitrary universe and uses Mathlib's Noetherian and integral
scheme predicates. Its function field is the stalk at the generic point. A Cartier divisor is
a family of classes in the quotients of the nonzero rational functions by the images of the
local-ring units, locally represented on an open neighborhood by a single rational function.
Effectivity means that at each point the class has a representative in the local ring.
Multiplication and division of classes express addition and subtraction of divisors.
Linear equivalence allows a single nonzero rational function to multiply the classes at all points.
The zero divisor is effective. Being a variety is a preference in the question.

Not stated here: The suggested proper nonprojective example, the reduction to finding a
nontrivial divisor class on that example, and the comments on Cartier divisors, effective
divisors, and Picard groups.
-/

namespace OMA.S_mo_430454

open AlgebraicGeometry TopologicalSpace

universe u

/-- The subgroup of rational functions given by the units of the local ring at a point. -/
noncomputable def stalkUnitImage (X : Scheme.{u}) [IsIntegral X] (x : X) :
    Subgroup X.functionFieldˣ :=
  (⊤ : Subgroup (X.presheaf.stalk x)ˣ).map
    (Units.map (algebraMap (X.presheaf.stalk x) X.functionField).toMonoidHom)

/-- The group of germs of Cartier divisors at a point. -/
abbrev StalkDivisor (X : Scheme.{u}) [IsIntegral X] (x : X) :=
  X.functionFieldˣ ⧸ stalkUnitImage X x

/-- The class of a nonzero rational function modulo the local-ring units at a point. -/
noncomputable def stalkClass (X : Scheme.{u}) [IsIntegral X] (x : X) :
    X.functionFieldˣ →* StalkDivisor X x :=
  QuotientGroup.mk' (stalkUnitImage X x)

/-- A family of local classes that is locally represented by nonzero rational functions. -/
def CartierDivisor (X : Scheme.{u}) [IsIntegral X] : Type u :=
  { D : ∀ x : X, StalkDivisor X x //
    ∀ x : X, ∃ U : Opens X, x ∈ U ∧
      ∃ f : X.functionFieldˣ, ∀ y : X, (y ∈ U → D y = stalkClass X y f) }

/-- An effective Cartier divisor admits a regular local equation at every point. -/
def IsEffective (X : Scheme.{u}) [IsIntegral X] (D : CartierDivisor X) : Prop :=
  ∀ x : X, ∃ f : X.functionFieldˣ, D.1 x = stalkClass X x f ∧
    (f : X.functionField) ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField)

/-- A single principal divisor relates `D` to the difference of `E` and `F`. -/
def IsLinearlyEquivalentToDifference (X : Scheme.{u}) [IsIntegral X]
    (D E F : CartierDivisor X) : Prop :=
  ∃ f : X.functionFieldˣ, ∀ x : X, D.1 x = stalkClass X x f * (E.1 x / F.1 x)

theorem main :
    ∃ X : Scheme.{u}, AlgebraicGeometry.IsNoetherian X ∧
      ∃ _ : IsIntegral X, ∃ D : CartierDivisor X,
        ¬ (∃ E F : CartierDivisor X,
          IsEffective X E ∧ IsEffective X F ∧ IsLinearlyEquivalentToDifference X D E F) := by
  sorry

end OMA.S_mo_430454
