import Mathlib

/-!
Source: https://mathoverflow.net/questions/406847
Credit: @Kay0k1

Flat rank-one complex local system in a moving frame. Compute the Gauss-Manin derivative in flat coordinates and recover the connection coefficient in the moving frame by the product rule. No construction of the cohomology bundle.
-/

namespace OMA.S_mo_406847

theorem main :
  ∀ (e c : ℂ → ℂ) (t de dc : ℂ), HasDerivAt e de t → HasDerivAt c dc t → e t ≠ 0 →
    deriv (fun z => c z * e z) t / e t = dc + c t * (de / e t) := by
  sorry

end OMA.S_mo_406847
