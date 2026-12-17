import Mathlib

/-!
# Mixed products of modified Bessel functions at unequal arguments

Source: https://mathoverflow.net/questions/275952/series-representation-of-multiplication-of-two-modified-bessel-function
The arguments `u` and `v` stand for `a*z` and `b*z`. Complex powers and logarithms
use their principal branches, with the arguments off the nonpositive real axis.
The coefficient definitions use the standard reciprocal Gamma convention at poles.

The definitions of I and K follow DLMF 10.25.2, 10.27.4 and 10.31.1.
The integer formula uses harmonic numbers via `ψ(k+1) = H_k - γ`.
The integer order uses `natAbs` via DLMF 10.27.3.
-/

namespace OMA.S_mo_275952

open Complex
open scoped BigOperators

noncomputable def coefficient (μ x : ℂ) (k : ℕ) : ℂ :=
  x^k / ((k.factorial : ℂ) * Complex.Gamma (μ + k + 1))

noncomputable def convolution (μ η x y : ℂ) (m : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (m+1), coefficient μ x j * coefficient η y (m-j)

noncomputable def modifiedI (μ u : ℂ) : ℂ :=
  (u/2)^μ * ∑' k, coefficient μ ((u/2)^2) k

noncomputable def modifiedKNonIntegral (ν u : ℂ) : ℂ :=
  (Real.pi : ℂ) / (2 * Complex.sin (Real.pi * ν)) * (modifiedI (-ν) u - modifiedI ν u)

noncomputable def weightedCoefficient (n : ℕ) (y : ℂ) (k : ℕ) : ℂ :=
  (↑((harmonic k : ℝ) + (harmonic (n+k) : ℝ) - 2*Real.eulerMascheroniConstant) : ℂ) *
    coefficient n y k

noncomputable def finiteCoefficient (n : ℕ) (y : ℂ) (k : ℕ) : ℂ :=
  if k < n then ((n-k-1).factorial : ℂ) * (-y)^k / (k.factorial : ℂ) else 0

noncomputable def finiteProductCoefficient (μ : ℂ) (n : ℕ) (x y : ℂ) (m : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (m+1), coefficient μ x j * finiteCoefficient n y (m-j)

noncomputable def weightedProductCoefficient (μ : ℂ) (n : ℕ) (x y : ℂ) (m : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (m+1), coefficient μ x j * weightedCoefficient n y (m-j)

noncomputable def modifiedKIntegralOrder (n : ℕ) (v : ℂ) : ℂ :=
  let t := v/2
  (t^n)⁻¹ / 2 * (∑' k, finiteCoefficient n (t^2) k) +
  (-1 : ℂ)^(n+1) * Complex.log t * modifiedI (n : ℂ) v +
  (-1 : ℂ)^n * t^n / 2 * ∑' k, weightedCoefficient n (t^2) k

/-- Membership in the principal cut plane. -/
def OffCut (u : ℂ) : Prop := u.im ≠ 0 ∨ 0 < u.re

/-- Separate coefficient formulas for noninteger and integer orders of K. -/
theorem main :
    (∀ μ ν u v : ℂ, OffCut u → OffCut v → Complex.sin ((Real.pi : ℂ) * ν) ≠ 0 →
      modifiedI μ u * modifiedKNonIntegral ν v =
        (Real.pi : ℂ) * (u/2)^μ / (2 * Complex.sin (Real.pi * ν)) *
        ((v/2)^(-ν) * (∑' m, convolution μ (-ν) ((u/2)^2) ((v/2)^2) m) -
          (v/2)^ν * ∑' m, convolution μ ν ((u/2)^2) ((v/2)^2) m)) ∧
    (∀ (μ u v : ℂ) (order : ℤ), OffCut u → OffCut v →
      let n := order.natAbs
      let s := u/2
      let t := v/2
      let x := s^2
      let y := t^2
      modifiedI μ u * modifiedKIntegralOrder n v = s^μ *
        ((t^n)⁻¹ / 2 * (∑' m, finiteProductCoefficient μ n x y m) +
        (-1 : ℂ)^(n+1) * t^n * Complex.log t * (∑' m, convolution μ n x y m) +
        (-1 : ℂ)^n * t^n / 2 * ∑' m, weightedProductCoefficient μ n x y m)) := by
  sorry

end OMA.S_mo_275952
