import Mathlib

namespace OMA.S_mo_420963

/-- If the Ricci operator `R` on a finite-dimensional real vector space `V` splits
along a direct sum decomposition `V = ⨁ i, W i` into Einstein subspaces of dimension
at least `2` with strictly positive Einstein constants `c i > 0`, then every eigenvalue
of `R` is strictly positive and has geometric multiplicity at least `2`. -/
theorem main :
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (R : Module.End ℝ V) (k : ℕ) (W : Fin k → Submodule ℝ V) (c : Fin k → ℝ),
      DirectSum.IsInternal W →
      (∀ i, 2 ≤ Module.finrank ℝ (W i)) →
      (∀ i, 0 < c i) →
      (∀ i, ∀ v ∈ W i, R v = c i • v) →
      ∀ (μ : ℝ), R.HasEigenvalue μ →
        0 < μ ∧ 2 ≤ Module.finrank ℝ (R.eigenspace μ) := by
  sorry

end OMA.S_mo_420963
