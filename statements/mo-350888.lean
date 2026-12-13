import Mathlib

/-!
# Rational functions and power series

Source: https://mathoverflow.net/questions/350888 (Bogdan Ion, 21 January 2020)
Credit: @Andyi955

Let `P(z) / Q(z)` be a rational function with complex coefficients whose Taylor series
`α(z) = ∑_{n ≥ 0} a_n z^n` around `z = 0` has radius of convergence `1`. Consider the power
series `|α|(z) = ∑_{n ≥ 0} |a_n| z^n`, which also has radius of convergence `1`. The question
asks whether `|α|(z)` must also be a rational function.

We identify a complex power series `∑_{n ≥ 0} c_n z^n` with its formal power series
`PowerSeries.mk c : PowerSeries ℂ`, and say that it is a rational function if there exist
polynomials `P, Q : Polynomial ℂ` with `Q ≠ 0` such that
`(Q : PowerSeries ℂ) * PowerSeries.mk c = (P : PowerSeries ℂ)`. For any power series with
positive radius of convergence (in particular radius `1`), this is equivalent to agreeing
with `P(z) / Q(z)` on an open neighborhood of `0` (and on the open unit disk after canceling
common factors). The radius of convergence is `(FormalMultilinearSeries.ofScalars ℂ a).radius`.
-/

namespace OMA.S_mo_350888

/-- A complex power series `∑_{n ≥ 0} c_n z^n` is a rational function if there exist polynomials
`P, Q ∈ ℂ[X]` with `Q ≠ 0` such that `Q(X) * ∑ c_n X^n = P(X)` in `ℂ⟦X⟧`. -/
def IsRationalPowerSeries (c : ℕ → ℂ) : Prop :=
  ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧ (Q : PowerSeries ℂ) * PowerSeries.mk c = (P : PowerSeries ℂ)

/-- If a complex rational function has Taylor series `∑_{n ≥ 0} a_n z^n` around `0` with radius
of convergence `1`, must the power series `∑_{n ≥ 0} ‖a_n‖ z^n` also be a rational function? -/
theorem main :
    ∀ a : ℕ → ℂ,
      IsRationalPowerSeries a →
      (FormalMultilinearSeries.ofScalars ℂ a).radius = 1 →
      IsRationalPowerSeries (fun n => (‖a n‖ : ℂ)) := by
  sorry

end OMA.S_mo_350888
