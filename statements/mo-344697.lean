import Mathlib

/-!
# The AM-GM inequality

The question recalls a proof that a closed hypersurface with mean curvature `H ≤ 1` has area at
least that of the unit sphere: at elliptic points the Gauss curvature (the product of the principal
curvatures) is at most `H^{n-1}` by the AM-GM inequality. Formalized here: that inequality:
for `n > 0` nonnegative reals, the geometric mean is at most the arithmetic mean.

Source: https://mathoverflow.net/questions/344697
-/

namespace OMA.S_mo_344697

theorem main : ∀ (n : ℕ) (k : Fin n → ℝ), 0 < n → (∀ i, 0 ≤ k i) →
    (∏ i, k i) ^ ((n : ℝ)⁻¹) ≤ (∑ i, k i) / n := by
  sorry

end OMA.S_mo_344697
