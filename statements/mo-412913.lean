import Mathlib

/-!
Source: https://mathoverflow.net/questions/412913

Does the Abel–Plana correction built from the sine of the gamma function tend
to zero on the positive real axis? F uses the complex gamma function and its
complex derivative, so that the values on both vertical half-lines are literal.
The integral is over the positive real half-line. Its finite truncations and
the integrability estimates in the proof justify the improper-integral interpretation.
The outer limit is taken along the positive real axis. No MathOverflow answer was posted.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_412913

noncomputable def F (z : ℂ) : ℂ :=
  Complex.sin (Complex.Gamma z)^2 * deriv Complex.Gamma z /
    Complex.exp (Complex.sin (Complex.Gamma z)^2)

noncomputable def truncated (x R : ℝ) : ℂ :=
  -Complex.I * ∫ y in 0..R, (F ((x:ℂ)+y*Complex.I)-F ((x:ℂ)-y*Complex.I)) /
    (Real.exp (2*Real.pi*y)-1 : ℂ)

noncomputable def correction (x : ℝ) : ℂ :=
  -Complex.I * ∫ y in Set.Ioi (0:ℝ), (F ((x:ℂ)+y*Complex.I)-F ((x:ℂ)-y*Complex.I)) /
    (Real.exp (2*Real.pi*y)-1 : ℂ)

theorem main : Filter.Tendsto correction Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_412913

