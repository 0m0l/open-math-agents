import Mathlib

/-!
# An Expression for $\log\zeta(ns)$ derived from the Limit of the truncated Prime $\zeta$ Function

Asked by draks ... at https://mathoverflow.net/questions/119210.
Credit: @evnsnclr

This states the single-summand claim in the second bullet of the question.
When `ns = z` for the pole or any zero `z`, the signed endpoint difference is
`log(log(x)/log(2))` at the pole and its negative at a zero. The respective
limits as the real cutoff tends to infinity are positive and negative infinity.

The sum starting at `n = 1` fixes `n` as a positive integer. The bullet uses
`ns = ρ` for arbitrary zeta zeros, so `s` and `z` are complex. The notation
`[li(t^(z/n-s))]₂ˣ` gives the real cutoff `x ≥ 2`. The displayed sign gives
`+1` at `z = 1` and `-1` at every zero. The limits use real parts, since the
stated singular values of the summand are real.

The question writes the logarithmic integral as `Ei((z/n-s) log x)` and cites
robjohn for taking the difference at coincident singular arguments. The
difference is represented by the interval integral in `u = log t`, using its
continuous value in the exponent at zero, as in that answer.
https://math.stackexchange.com/a/285413

Numerical controls used Simpson quadrature at `x = 2, 4, 16, 256` for the
pole `(n,s,z) = (1,1,1)` and the trivial zero `(3,-2/3,-2)`. Both signs of
the log ratio agreed within `1.4e-15`. At `x = 16`, the unsigned integral
also agreed with the difference of the Ei series within `3e-16` for the
exponents `0.1i` and `0.000001i`.

Not stated here: the full zero-sum identity, including its values at the
pole and zeros, requires control of the remaining summands. The prime-counting
integral and the comparison of linear terms at `s = 0` are separate proposals.
-/

namespace OMA.S_mo_119210

open Filter Topology

noncomputable def logarithmicIntegralDifference (w : ℂ) (x : ℝ) : ℂ :=
  ∫ u in Real.log 2..Real.log x, Complex.exp (w * (u : ℂ)) / (u : ℂ)

noncomputable def summandSign (z : ℂ) : ℂ :=
  if z = 1 then 1 else -1

noncomputable def signedSummand (n : ℕ) (s z : ℂ) (x : ℝ) : ℂ :=
  summandSign z * logarithmicIntegralDifference ((z - (n : ℂ) * s) / (n : ℂ)) x

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (s z : ℂ),
    (z = 1 ∨ riemannZeta z = 0) → (n : ℂ) * s = z →
    (∀ x : ℝ, 2 ≤ x →
      signedSummand n s z x = summandSign z * (Real.log (Real.log x / Real.log 2) : ℂ)) ∧
    Tendsto (fun x : ℝ ↦ (signedSummand n s z x).re) atTop
      (if z = 1 then atTop else atBot) := by
  sorry

end OMA.S_mo_119210

