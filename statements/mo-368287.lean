import Mathlib

/-!
# Looking for an algorithm that finds lowest cost linear subspace containing the vector

Source: https://mathoverflow.net/questions/368287
Credit: @marcusbuffett
-/

namespace OMA.S_mo_368287

open scoped BigOperators
open Submodule Module

/-- Enumerate only subsets of size at most the ambient dimension. A subset passes the rank test if adjoining the target does not increase rank. A least-cost passing subset is optimal among all subsets. -/
theorem main : ∀ (n N : ℕ) (v : Fin N → Fin n → ℤ) (u : Fin n → ℤ) (c : Fin N → ℕ),
    (∀ i, 0 < c i) →
    let V : Fin N → Fin n → ℝ := fun i j => v i j
    let U : Fin n → ℝ := fun j => u j
    let W := fun S : Finset (Fin N) => span ℝ (V '' (S : Set (Fin N)))
    let cost := fun S : Finset (Fin N) => ∑ i ∈ S, c i
    (∀ S, U ∈ W S ↔ finrank ℝ (W S ⊔ (ℝ ∙ U) : Submodule ℝ (Fin n → ℝ)) = finrank ℝ (W S)) ∧
    (U ∈ W Finset.univ ↔ ∃ S : Finset (Fin N), S.card ≤ n ∧ U ∈ W S ∧
      ∀ T : Finset (Fin N), U ∈ W T → cost S ≤ cost T) := by sorry

end OMA.S_mo_368287
