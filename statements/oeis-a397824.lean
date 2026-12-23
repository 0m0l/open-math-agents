import Mathlib

/-!
# A397824: Decimal expansion of Product_{p prime} (1-1/p)^9 * (1 + 9/p + 9/p^2 + 1/p^3)

Source: https://oeis.org/A397824
Credit: @Jakeybakeypants

The OEIS entry states that this constant, `c = 0.000214681409775622...`,
appears in the conjectured asymptotic formula for the eighth power moment of
the Riemann zeta function on the critical line (Keating and Snaith, 1998;
Conrey and Gonek, 2001):

  Integral_{t=0..T} |zeta(1/2 + i*t)|^8 dt ~ (24024/16!) * c * T * log(T)^16.

The asymptotic equivalence is stated as: the ratio of the two sides tends to
`1` as the real number `T` tends to infinity.
-/

namespace OMA.S_oeis_a397824

open Filter

/-- The constant `c = ∏_{p prime} (1 - 1/p)^9 * (1 + 9/p + 9/p^2 + 1/p^3)`. -/
noncomputable def c : ℝ :=
  ∏' p : Nat.Primes,
    (1 - 1 / ((p : ℕ) : ℝ)) ^ 9 *
      (1 + 9 / ((p : ℕ) : ℝ) + 9 / ((p : ℕ) : ℝ) ^ 2 + 1 / ((p : ℕ) : ℝ) ^ 3)

/-- The eighth moment conjecture for the Riemann zeta function:
`∫_0^T |ζ(1/2 + it)|^8 dt ~ (24024/16!) * c * T * (log T)^16`. -/
theorem main :
    Tendsto
      (fun T : ℝ =>
        (∫ t in (0 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 8) /
          ((24024 / (Nat.factorial 16 : ℝ)) * c * T * Real.log T ^ 16))
      atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a397824
