import Mathlib

/-!
Source: https://mathoverflow.net/questions/227524
Credit: @Kay0k1

Imaginary quadratic CM, prime conductor. Assuming the Nakkajima–Taguchi height correction, the nonmaximal order height strictly exceeds the maximal one for all three splitting types. The height formula itself is an input.
-/

namespace OMA.S_mo_227524

theorem main : ∀ (p χ H h : ℝ) (hp : 2 ≤ p) (hc : -1 ≤ χ ∧ χ ≤ 1)
    (formula : h = H + Real.log p / 2 * (1 - (1-χ)/(p-χ))), H < h := by
  sorry

end OMA.S_mo_227524
