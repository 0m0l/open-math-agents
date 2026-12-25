import Mathlib

/-!
Source: https://mathoverflow.net/questions/248923
Credit: @Kay0k1

Finite additive correlation underlying cancellation questions for the Moebius function: the square of every real partial sum splits into diagonal energy and twice the ordered off-diagonal correlations. No RH implication asserted.
-/

namespace OMA.S_mo_248923

theorem main :
  ∀ (f : ℕ → ℝ) (N : ℕ),
    (∑ i ∈ Finset.range N, f i)^2 = (∑ i ∈ Finset.range N, (f i)^2) +
      2 * ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, f i * f (i + (j-i)) := by
  sorry

end OMA.S_mo_248923
