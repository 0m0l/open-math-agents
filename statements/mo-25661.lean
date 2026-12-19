import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Irrationality in the generalized Erdős–Moser equation
Source: https://mathoverflow.net/questions/25661
The motivating irrationality claim in the nontrivial range k>1,
not the question about convergence of the asymptotic series. -/
open scoped BigOperators

namespace OMA.S_mo_25661

theorem main :
    ∀ (t m : ℕ) (ht : 0 < t) (hm : 1 < m) (k : ℝ) (hk : 1 < k)
      (heq : (∑ a ∈ Finset.range (m - 1), Real.rpow ((a : ℝ) + 1) k) =
        (t : ℝ) * Real.rpow (m : ℝ) k),
      ∀ r : ℚ, k / (m : ℝ) ≠ (r : ℝ) := by
  sorry

end OMA.S_mo_25661
