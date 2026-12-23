import Mathlib

/-!
# Large-frequency asymptotics of the Fourier transform of exp(−x⁴)
Source: https://mathoverflow.net/questions/366816

The leading oscillation is obtained by shifting the contour to the height of the
saddle points and applying dominated convergence to a rescaled Gaussian. Frequency
is parametrized by k = 4r³. After multiplying the Fourier integral by
r exp(3r⁴/2), its difference from the displayed leading oscillation tends to zero.
The Gaussian constant is written using the principal complex square root.
The MathOverflow question has no posted answer; a comment there quotes the same
leading term from a paper cited by Johannes Trost.
-/

namespace OMA.S_mo_366816

open Filter MeasureTheory
open scoped Topology

noncomputable def saddle : ℂ := (Real.sqrt 3 / 2 : ℝ) + Complex.I / 2

noncomputable def kernel (k : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-z ^ 4 + Complex.I * (k : ℂ) * z)

noncomputable def gauss : ℂ := ((Real.pi : ℂ) / (6 * saddle ^ 2)) ^ (1 / 2 : ℂ)

theorem main :
    Tendsto (fun r : ℝ =>
      (r * Real.exp (3 / 2 * r ^ 4) : ℝ) * (∫ x : ℝ, kernel (4 * r ^ 3) x) -
        (2 * (Complex.exp (Complex.I * ((3 * (Real.sqrt 3 / 2) * r ^ 4 : ℝ) : ℂ)) * gauss).re : ℝ))
      atTop (𝓝 (0 : ℂ)) := by
  sorry

end OMA.S_mo_366816
