import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Steepest Descent vs. On-Contour Critical Points (MO-489303)

For an analytic phase function `f : ℂ → ℂ` and an oscillatory/Laplace-type contour integral
`I(n) = ∫ x : ℝ, exp (i * n * f(x))` along the contour `γ = ℝ`, MathOverflow question 489303
asks whether the presence of a critical point on the original contour
(`{z ∈ γ | f'(z) = 0} ≠ ∅`) forces the steepest descent contour `γ*` to pass through one of
those on-contour critical points and prevents off-contour critical points `{z ∉ γ | f'(z) = 0}`
from governing the large-`n` asymptotics.

This statement formalizes the negative answer and its contrast with the Laplace baseline:

1. **Counterexample (off-contour saddle dominance)**: There exists an entire function
   `f : ℂ → ℂ` (explicitly `f(z) = i * (z - i) ^ 4 + 2 * i * (z - i) ^ 2`) having a
   nondegenerate critical point on `ℝ` (`z = 0`), yet possessing an off-contour critical point
   `z₁ = x₁ + i * y₁` (`y₁ ≠ 0`, explicitly `z₁ = i`) whose horizontal line `γ*(x) = x + i * y₁`
   (disjoint from `ℝ`) is a global steepest descent line of `i * f`, satisfies the exact Cauchy
   contour deformation identity `∫ x : ℝ, exp (i * n * f(x)) = ∫ x : ℝ, exp (i * n * f(x + i * y₁))`
   for every `n > 0`, and determines the exact leading asymptotics
   `√n * exp (-n * i * f(z₁)) * I(n) → √(π / 2) ≠ 0` as `n → ∞`, whereas every on-contour
   critical point `x₀ ∈ ℝ` has strictly larger `Re(i * f(x₀))` and fails to govern the
   asymptotics (`exp (-n * i * f(x₀)) * I(n) → 0`).
2. **Laplace baseline**: For `f₀(z) = i * z ^ 2` (so `exp (i * n * f₀(x)) = exp (-n * x ^ 2)`),
   the real axis `y₀ = 0` itself is the global steepest descent line through `0 ∈ ℝ`, with
   exact integral `√(π / n)` for all `n > 0`.
-/

namespace OMA.S_mo_489303

open Complex Filter MeasureTheory Topology

/-- A horizontal contour `γ*(x) = x + i * y₀` in `ℂ` is a global steepest descent line of the
exponent `z ↦ i * f(z)` through the saddle point `z₀ = x₀ + i * y₀` if `f'(z₀) = 0`, the
imaginary part `Im(i * f(z))` is constant along `γ*` (constant phase), and the real part
`Re(i * f(z))` attains its unique strict global maximum along `γ*` at `x = x₀`. -/
def IsSteepestDescentLine (f : ℂ → ℂ) (y₀ x₀ : ℝ) : Prop :=
  deriv f ((x₀ : ℂ) + (y₀ : ℂ) * I) = 0 ∧
  (∀ x : ℝ, (I * f ((x : ℂ) + (y₀ : ℂ) * I)).im = (I * f ((x₀ : ℂ) + (y₀ : ℂ) * I)).im) ∧
  (∀ x : ℝ, x ≠ x₀ →
    (I * f ((x : ℂ) + (y₀ : ℂ) * I)).re < (I * f ((x₀ : ℂ) + (y₀ : ℂ) * I)).re)

/-- **Disproof of on-contour saddle dominance in the steepest descent method (MO-489303)**:
1. There exists an entire function `f : ℂ → ℂ` whose critical set meets `ℝ` at a nondegenerate
   saddle point, yet whose global steepest descent contour is a horizontal line disjoint from `ℝ`
   passing through an off-contour nondegenerate saddle point `x₁ + i * y₁` (`y₁ ≠ 0`); for every
   `n > 0` the integral along `ℝ` equals the integral along the off-contour steepest descent line,
   its exact leading asymptotics as `n → ∞` is governed by `x₁ + i * y₁` with limit `√(π / 2)`,
   and every on-contour critical point `x₀ ∈ ℝ` has strictly larger `Re(i * f(x₀))` and fails to
   govern the asymptotics.
2. In contrast, for the Laplace baseline `f₀(z) = i * z ^ 2`, the real axis `y₀ = 0` is already
   a global steepest descent line through `0 ∈ ℝ` with exact integral `√(π / n)` for all `n > 0`. -/
theorem main :
    (∃ f : ℂ → ℂ,
      Differentiable ℂ f ∧
      (∃ x₀ : ℝ, deriv f (x₀ : ℂ) = 0 ∧ deriv (deriv f) (x₀ : ℂ) ≠ 0) ∧
      (∃ x₁ y₁ : ℝ,
        y₁ ≠ 0 ∧
        deriv (deriv f) ((x₁ : ℂ) + (y₁ : ℂ) * I) ≠ 0 ∧
        IsSteepestDescentLine f y₁ x₁ ∧
        (∀ n : ℝ, 0 < n →
          Integrable (fun x : ℝ => Complex.exp (I * (n : ℂ) * f (x : ℂ))) ∧
          (∫ x : ℝ, Complex.exp (I * (n : ℂ) * f (x : ℂ))) =
            ∫ x : ℝ, Complex.exp (I * (n : ℂ) * f ((x : ℂ) + (y₁ : ℂ) * I))) ∧
        Tendsto
          (fun n : ℝ =>
            ((Real.sqrt n : ℝ) : ℂ) *
              Complex.exp (-(n : ℂ) * (I * f ((x₁ : ℂ) + (y₁ : ℂ) * I))) *
              (∫ x : ℝ, Complex.exp (I * (n : ℂ) * f (x : ℂ))))
          atTop (nhds ((Real.sqrt (Real.pi / 2) : ℝ) : ℂ)) ∧
        (∀ x₀ : ℝ, deriv f (x₀ : ℂ) = 0 →
          (I * f ((x₁ : ℂ) + (y₁ : ℂ) * I)).re < (I * f (x₀ : ℂ)).re ∧
          Tendsto
            (fun n : ℝ =>
              Complex.exp (-(n : ℂ) * (I * f (x₀ : ℂ))) *
                (∫ x : ℝ, Complex.exp (I * (n : ℂ) * f (x : ℂ))))
            atTop (nhds 0)))) ∧
    (IsSteepestDescentLine (fun z : ℂ => I * z ^ 2) 0 0 ∧
      ∀ n : ℝ, 0 < n →
        (∫ x : ℝ, Complex.exp (I * (n : ℂ) * (I * (x : ℂ) ^ 2))) =
          ((Real.sqrt (Real.pi / n) : ℝ) : ℂ)) := by
  sorry

end OMA.S_mo_489303
