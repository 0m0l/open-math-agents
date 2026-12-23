import Mathlib

/-!
# Maximum principle for poly-harmonic equations

Source: https://mathoverflow.net/questions/447342 (Davidi Cone, 2023-05-23; CC BY-SA).
Credit: @Toolbloxindex

The question is whether every nonnegative, nonzero classical solution of the displayed equation is
strictly positive at every point: “if $u_1\geq 0$ and $u_1\neq 0$, and satisfies poly-harmonic equations$$(-\Delta)^m u_1=|u_1|^{\frac{4m}{n-2m}} u_1\quad \text { on }\, \mathbb{R}^n,\quad n>2m, \quad m \geq 1, \mathbb{N}_+,$$
can we obtain $u_1>0$ like the case $m=1$？”

Conventions: The dimension `n` and order parameter `m` are natural numbers with `2 * m < n` and
`1 ≤ m`. The real-valued function `u` is defined on `EuclideanSpace ℝ (Fin n)`. The equation is
read classically on the whole space, with `ContDiff ℝ` of order `2 * m` and pointwise equality.
The notation `Δ` is Mathlib's Euclidean Laplacian, and `^[m]` iterates the operator that negates
its output after each application. The exponent is evaluated over `ℝ` and applied with `Real.rpow`
to the pointwise absolute value. Nonnegativity and strict positivity are pointwise, and `u ≠ 0`
means that `u` differs from the zero function.

Not stated here: The introductory assertion that the usual maximum principle gives the result
for the second-order equation on its own. The case `m = 1` is included in the question's range.
-/

namespace OMA.S_mo_447342

open scoped Laplacian

theorem main :
    ∀ (n m : ℕ),
      ((2 * m < n ∧ 1 ≤ m) →
        ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
          (((∀ x, 0 ≤ u x) ∧
            u ≠ 0 ∧
            ContDiff ℝ (2 * m : ℕ) u ∧
            (∀ x,
              ((fun v : EuclideanSpace ℝ (Fin n) → ℝ => -(Δ v))^[m]) u x =
                Real.rpow |u x| (4 * (m : ℝ) / ((n : ℝ) - 2 * (m : ℝ))) * u x)) →
            (∀ x, 0 < u x))) := by
  sorry

end OMA.S_mo_447342
