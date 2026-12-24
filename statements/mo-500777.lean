import Mathlib

/-!
Source: https://mathoverflow.net/questions/500777
Credit: @Kay0k1

For a real line bundle over a point, distinct scalar subgroups have identical fixed subspaces. This rules out an unrestricted fixed-space bijection, not a correspondence on closed objects of a Galois connection.
-/

namespace OMA.S_mo_500777

theorem main :
  ∃ H K : Subgroup ℝˣ, H ≠ K ∧
    {x : ℝ | ∀ a ∈ H, (a : ℝ) * x = x} = {0} ∧
    {x : ℝ | ∀ a ∈ K, (a : ℝ) * x = x} = {0} := by
  sorry

end OMA.S_mo_500777
