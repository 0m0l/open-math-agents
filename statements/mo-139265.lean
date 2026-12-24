import Mathlib

/-!
Source: https://mathoverflow.net/questions/139265
Credit: @Kay0k1

Height powers in the upper half plane: for all natural exponents compute the spectral parameter of the positive hyperbolic Laplacian on horizontal-constant functions. Not the full Plancherel measure.
-/

namespace OMA.S_mo_139265

theorem main :
  ∀ (r : ℕ) (y : ℝ), -y^2 * deriv (deriv (fun t : ℝ => t^(r+2))) y =
    ((r:ℝ)+2)*(1-((r:ℝ)+2))*y^(r+2) := by
  sorry

end OMA.S_mo_139265
