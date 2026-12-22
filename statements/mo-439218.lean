import Mathlib

/-!
# Fourier series of an entire function of a cosine
Source: https://mathoverflow.net/questions/439218
The asker wants the Fourier series of `t ↦ f (a cos (ω t))` in terms of the derivatives of `f`.
For an entire function `f` (a real function with a power series at `0` of infinite radius of
convergence) we prove that the `n`-th cosine Fourier integral over one period (substituting
`θ = ω t`) is the convergent series
`2π ∑ₖ f^{(n+2k)}(0) (a/2)^{n+2k} / (k! (n+k)!)`,
so the Fourier coefficients are given by Bessel-type series in the derivatives of `f` at `0`
(for `f = exp` they are the modified Bessel functions `I_n(a)`).
-/

namespace OMA.S_mo_439218

theorem main : ∀ (f : ℝ → ℝ) (p : FormalMultilinearSeries ℝ ℝ ℝ),
    HasFPowerSeriesOnBall f p 0 ⊤ → ∀ (a : ℝ) (n : ℕ),
    HasSum (fun k : ℕ => 2 * Real.pi * iteratedDeriv (n + 2 * k) f 0 * (a / 2) ^ (n + 2 * k) /
        ((k.factorial : ℝ) * ((n + k).factorial : ℝ)))
      (∫ θ in (0 : ℝ)..2 * Real.pi, f (a * Real.cos θ) * Real.cos (n * θ)) := by
  sorry

end OMA.S_mo_439218
