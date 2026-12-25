import Mathlib

/-!
Source: https://mathoverflow.net/questions/133642
Credit: @Kay0k1

Scalar logarithmic ODE on the universal cover z = exp w: the solution exp(a w) has deck multiplier exp(2 pi i a), and the degree p pullback raises that multiplier to its p-th power. This models the monodromy power law, not the full local Galois or Tannakian correspondence.
-/

namespace OMA.S_mo_133642

theorem main :
  ∀ (a w : ℂ) (p : ℕ),
    HasDerivAt (fun u : ℂ => Complex.exp (a*u)) (a * Complex.exp (a*w)) w ∧
    Complex.exp (a*(w + 2*Real.pi*Complex.I)) =
      Complex.exp (a*w) * Complex.exp (a*(2*Real.pi*Complex.I)) ∧
    Complex.exp (a*((p : ℂ)*(w + 2*Real.pi*Complex.I))) =
      Complex.exp (a*((p : ℂ)*w)) * Complex.exp (a*(2*Real.pi*Complex.I)) ^ p := by
  sorry

end OMA.S_mo_133642
