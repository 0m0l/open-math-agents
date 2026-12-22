import Mathlib

/-!
# Integrating over the intersection of convex regions

Source: https://mathoverflow.net/questions/178913
Credit: @harryxo

The question asks how to integrate over the intersection of finitely many convex
regions using their individual descriptions, without first determining the boundary
of the intersection. The indicator-function method described in the discussion
multiplies the integrand by the product of the individual region indicators.

Formalization notes:
* The ambient space is real Euclidean space of arbitrary finite dimension, with
  Lebesgue measure. A finite index type parametrizes the regions.
* Each region is an arbitrary convex set. No boundary regularity is assumed.
* The real-valued integrand on the right uses only the individual membership tests.
  For an integrable function on the intersection the integrals have their usual
  Lebesgue interpretation.
-/

open MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_178913

theorem main : ∀ (n : ℕ) (ι : Type) [Fintype ι]
    (region : ι → Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ),
    (∀ i, Convex ℝ (region i)) →
    (∫ x in ⋂ i, region i, f x) =
      ∫ x, (∏ i, (region i).indicator (fun _ => (1 : ℝ)) x) * f x := by
  sorry

end OMA.S_mo_178913
