import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# A397823: the sixth power moment of the Riemann zeta function on the critical line

Source: https://oeis.org/A397823
Credit: @pix3l-p33p3r

A397823 is the decimal expansion of the constant
`c = Product_{p prime} (1 - 1/p)^4 * (1 + 4/p + 1/p^2) = 0.0493216735794...`.
The entry records the conjectured asymptotic formula for the sixth power moment of the Riemann
zeta function on the critical line (Conrey and Ghosh, 1989; Keating and Snaith, 1998; Conrey and
Gonek, 2001):
`Integral_{t=0..T} |zeta(1/2 + i*t)|^6 dt ~ (42/9!) * c * T * log(T)^9`.

Conventions:
* `c` is the Euler product over all primes, written as Mathlib's unconditional product over
  `Nat.Primes`; its factors are `1 + O(1/p^2)`, so the product converges absolutely.
* `zeta` is Mathlib's `riemannZeta` (the meromorphic continuation), evaluated at `1/2 + i t`.
* `log` is the natural logarithm `Real.log`, and `9! = Nat.factorial 9 = 362880`.
* `~` is `Asymptotics.IsEquivalent` as `T` tends to infinity (`Filter.atTop`).
-/

namespace OMA.S_oeis_a397823

/-- The constant `c = ∏_p (1 - 1/p)^4 (1 + 4/p + 1/p^2)` whose decimal expansion is A397823. -/
noncomputable def eulerProduct : ℝ :=
  ∏' p : Nat.Primes,
    (1 - 1 / ((p : ℕ) : ℝ)) ^ 4 * (1 + 4 / ((p : ℕ) : ℝ) + 1 / ((p : ℕ) : ℝ) ^ 2)

/-- The sixth power moment `∫_0^T |ζ(1/2 + i t)|^6 dt`. -/
noncomputable def sixthMoment (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 6

/-- The conjectured asymptotic formula for the sixth moment recorded in A397823. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop sixthMoment
      (fun T : ℝ => 42 / ((Nat.factorial 9 : ℕ) : ℝ) * eulerProduct * T * Real.log T ^ 9) := by
  sorry

end OMA.S_oeis_a397823
