import Mathlib

/-!
Source: https://mathoverflow.net/questions/477684
Credit: @Kay0k1

Kronecker affine quiver with two arrows from source to sink, dimension (1,1).
Compute the two simple Hall products as Euler characteristics of subrepresentation
fibres: one is constant one and the reverse is the indicator of the origin.
Each candidate coordinate subspace pair is unique, so fibres are empty or points.
This computes constructible structure functions, not the full algebra.
-/

namespace OMA.S_mo_477684

open scoped Classical

noncomputable def fibreEuler (a b : ℂ) (U V : Submodule ℂ ℂ) : ℤ :=
  if ∀ z ∈ U, a*z ∈ V ∧ b*z ∈ V then 1 else 0

theorem main :
  ∀ a b : ℂ, fibreEuler a b ⊥ ⊤ = 1 ∧
    fibreEuler a b ⊤ ⊥ = (if a = 0 ∧ b = 0 then 1 else 0) := by
  sorry

end OMA.S_mo_477684
