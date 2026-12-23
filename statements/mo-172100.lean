import Mathlib

/-!
# Expression for infinite sum of two Bessel functions and a power

Source: https://mathoverflow.net/questions/172100
Credit: @bufoproover

For arbitrary integers `l` and `m` and strictly positive real numbers `A`, `B`,
`a`, `b`, and `x`, find an expression for the sum over all integers `k` of
`A^|l-k| B^|k| J_(k+m)(a*x) J_k(b*x)`. Here `J` is the Bessel function of the
first kind, defined by its power series for nonnegative integer orders and
extended by `J_(-n)(y) = (-1)^n J_n(y)` for nonnegative integers `n`. The
absolute values give nonnegative integer exponents, and `HasSum` interprets
the bilateral series as an unordered sum, including the term at zero once.
The source seeks to evaluate this sum before performing a separate integration
involving the two Bessel factors.

An exact quadrature with no remaining infinite sum over the Bessel orders
counts as an expression here; no narrower special-function closed form is
required. Put `q = A*B`, `L = min 0 l`, and `U = max 0 l`. Retain the finite
block from `L` through `U`, inclusive, and evaluate the tails `k > U` and
`k < L` by normalized contour integrals of radii `2*q` and `1/(2*q)`,
respectively. All circles are centered at zero and oriented counterclockwise.
The normalization uses `dz/z` and division by `2*pi*i`. The Laurent generating
function in the tail integrands is given without a series by a normalized
unit-circle integral extracting the coefficient of order `m`.
-/

namespace OMA.S_mo_172100

noncomputable def besselJInt (n : ℤ) (y : ℝ) : ℝ :=
  let d : ℕ := n.natAbs
  let s : ℝ := tsum (fun j : ℕ =>
    (-1 : ℝ) ^ j * (y / 2) ^ (2 * j + d) /
      ((Nat.factorial j : ℝ) * (Nat.factorial (j + d) : ℝ)))
  if n < 0 then (-1 : ℝ) ^ d * s else s

noncomputable def normalizedCircleIntegral (r : ℝ) (f : ℂ → ℂ) : ℂ :=
  circleIntegral (fun z => f z / z) 0 r / (2 * (Real.pi : ℂ) * Complex.I)

noncomputable def grafGenerating (m : ℤ) (u v z : ℂ) : ℂ :=
  normalizedCircleIntegral 1 (fun w =>
    Complex.exp (((u - v / z) * w + (v * z - u) / w) / 2) * w ^ (-m))

theorem main :
    ∀ (l m : ℤ) (A B a b x : ℝ),
      0 < A → 0 < B → 0 < a → 0 < b → 0 < x →
      let q : ℝ := A * B
      let L : ℤ := min 0 l
      let U : ℤ := max 0 l
      let summand : ℤ → ℝ := fun k =>
        A ^ (l - k).natAbs * B ^ k.natAbs *
          besselJInt (k + m) (a * x) * besselJInt k (b * x)
      let F := grafGenerating m ((a * x : ℝ) : ℂ) ((b * x : ℝ) : ℂ)
      HasSum summand
        (Finset.sum (Finset.Icc L U) summand +
          A ^ (-l) * (normalizedCircleIntegral (2 * q) (fun z =>
            F z * ((q : ℂ) / z) ^ (U + 1).toNat / (1 - (q : ℂ) / z))).re +
          A ^ l * (normalizedCircleIntegral (1 / (2 * q)) (fun z =>
            F z * ((q : ℂ) * z) ^ (1 - L).toNat / (1 - (q : ℂ) * z))).re) := by
  sorry

end OMA.S_mo_172100
