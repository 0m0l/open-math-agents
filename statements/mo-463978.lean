import Mathlib

/-!
Source: https://mathoverflow.net/questions/463978
Credit: @Kay0k1

Abstract continuation criterion for a maximal PDE trajectory. A positive uniform restart time on each bounded ball forces the norm to tend to infinity at a finite endpoint, not merely to be unbounded. No compact embedding or convergence of states is required. Local theory and compatibility with the maximal trajectory are encoded by the restart inequality.
-/

namespace OMA.S_mo_463978

theorem main :
    ∀ (T : ℝ) (u : ℝ → ℝ), 0 < T →
      (∀ R : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < T → u t ≤ R → t + δ ≤ T) →
      Filter.Tendsto u (nhdsWithin T (Set.Iio T)) Filter.atTop := by
  sorry

end OMA.S_mo_463978
