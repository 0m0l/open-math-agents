import Mathlib

namespace OMA.S_mo_423251

open MeasureTheory Filter

noncomputable def h (n : ℕ) : ℝ :=
  (Real.sqrt (2 * (n : ℝ) + 1))⁻¹

def normalizedSolution (n : ℕ) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧
  MemLp u 2 volume ∧
  lpNorm u 2 volume = 1 ∧
  ∀ x : ℝ, -(h n ^ 2) * deriv (deriv u) x + (x ^ 2 - 1) * u x = 0

-- The requested local L² upper bound, uniform over the allowed radii
-- and all normalized solutions at each sufficiently large index.
theorem main :
    ∀ C : ℝ, 0 < C → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n : ℕ in atTop, ∀ u : ℝ → ℝ, normalizedSolution n u →
        ∀ ε : ℝ, 0 < ε → ε ≤ C * h n ^ (2 / 3 : ℝ) →
          lpNorm u 2 (volume.restrict {x : ℝ | |x - 1| < ε}) ≤
            K * ε ^ (1 / 4 : ℝ) := by sorry

end OMA.S_mo_423251
