import Mathlib

/-!
Source: https://mathoverflow.net/questions/368759
Credit: @Kay0k1

Finite discrete even K-homology in the integer multiplicity model: every integer functional on the K-theory rank lattice is uniquely a weighted sum of point evaluations. No analytic cycle identification or infinite space result.
-/

namespace OMA.S_mo_368759

theorem main :
  ∀ (I : Type) [Fintype I] (L : (I → ℤ) →ₗ[ℤ] ℤ),
    ∃! w : I → ℤ, ∀ x : I → ℤ, L x = ∑ i, x i * w i := by
  sorry

end OMA.S_mo_368759
