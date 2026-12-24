import Mathlib

namespace OMA.S_mo_321364

/-- Binned mutual information between a continuous variable partitioned into `m` bins
and a discrete variable with `k` outcomes, given joint bin probabilities `p i j`. -/
noncomputable def binnedMutualInfo {m k : ℕ} (p : Fin m → Fin k → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin k,
    p i j * Real.log (p i j / ((∑ j' : Fin k, p i j') * (∑ i' : Fin m, p i' j)))

/-- Shannon entropy of the discrete marginal distribution `p_D(j) = ∑ i, p i j`. -/
noncomputable def discreteEntropy {m k : ℕ} (p : Fin m → Fin k → ℝ) : ℝ :=
  -∑ j : Fin k, (∑ i : Fin m, p i j) * Real.log (∑ i : Fin m, p i j)

/-- For any finite binning of a continuous variable and discrete variable with joint
distribution `p`, the binned mutual information is non-negative and bounded above by
the Shannon entropy of the discrete marginal. -/
theorem main :
    ∀ (m k : ℕ) (p : Fin m → Fin k → ℝ),
      (∀ i j, 0 ≤ p i j) →
      (∑ i : Fin m, ∑ j : Fin k, p i j) = 1 →
      0 ≤ binnedMutualInfo p ∧ binnedMutualInfo p ≤ discreteEntropy p := by
  sorry

end OMA.S_mo_321364
