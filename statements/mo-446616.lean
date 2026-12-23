import Mathlib

namespace OMA.S_mo_446616

/-- Every $C^1$ global solution $u : \mathbb{R} \to \mathbb{R}$ of the 1D eikonal equation
$|u'(x)| = 1$ on $\mathbb{R}$ is an affine function of slope $\pm 1$. -/
theorem main :
    ∀ u : ℝ → ℝ, ContDiff ℝ 1 u → (∀ x : ℝ, |deriv u x| = 1) →
      ∃ c : ℝ, (∀ x : ℝ, u x = x + c) ∨ (∀ x : ℝ, u x = -x + c) := by
  sorry

end OMA.S_mo_446616
