import Mathlib

/-!
# A positive instance of the general Noether problem

Source: https://mathoverflow.net/questions/443889
Credit: @kent234535

This answers the request for a positive example outside the permutation,
linear and monomial cases. The ground field is the two-element field.
The rational function field has two variables. Its cyclic group of order
seven has a purely transcendental fixed field on two displayed generators.
The group has no faithful two-dimensional linear or integral monomial
representation, even after changing rational coordinates.
-/

namespace OMA.S_mo_443889

abbrev Ground := ZMod 2
abbrev FunctionField := FractionRing (MvPolynomial (Fin 2) Ground)

def RealizesAsMatrices (G R : Type*) [Group G] [CommRing R] : Prop :=
  ∃ h : G →* (Matrix (Fin 2) (Fin 2) R)ˣ, Function.Injective h

def claim : Prop :=
  ∃ σ : FunctionField ≃ₐ[Ground] FunctionField,
    orderOf σ = 7 ∧
    (∃ f : Fin 2 → FunctionField, AlgebraicIndependent Ground f ∧
      IntermediateField.fixedField (Subgroup.zpowers σ) =
        IntermediateField.adjoin Ground (Set.range f)) ∧
    (¬ RealizesAsMatrices (Subgroup.zpowers σ) Ground) ∧
    (¬ RealizesAsMatrices (Subgroup.zpowers σ) ℤ)

theorem main : claim := by
  sorry

end OMA.S_mo_443889
