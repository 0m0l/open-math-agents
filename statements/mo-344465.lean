import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Orthonormality of the trigonometric Fourier system on the circle `[0, 2π]`

Source: https://mathoverflow.net/questions/344465 (question body, Context).

In motivating the Peter-Weyl theorem on compact Lie groups, the question notes that in the
simplest case of the circle group, the trigonometric functions form an orthonormal basis of
the function spaces of interest.

Here we formalize the `L^2([0, 2π])` orthonormality relations for both the complex
exponential system `{e^{imx}}_{m ∈ ℤ}` and the real trigonometric system
`{cos(mx), sin(mx)}_{m ≥ 1}`:
1. For all `m n : ℤ`,
   `(2 * Real.pi : ℂ)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * m * x) * starRingEnd ℂ (Complex.exp (Complex.I * n * x)) = if m = n then 1 else 0`.
2. For all `m n : ℕ` with `1 ≤ m` and `1 ≤ n`,
   - `(Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (m * x) * Real.cos (n * x) = if m = n then 1 else 0`,
   - `(Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin (m * x) * Real.sin (n * x) = if m = n then 1 else 0`,
   - `∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (m * x) * Real.sin (n * x) = 0`.

Credit: @yhay81

Not stated here: completeness of the Fourier system, the Peter-Weyl theorem for general
compact Lie groups, or metric perturbations of the Laplacian.
-/

namespace OMA.S_mo_344465

theorem main :
    (∀ m n : ℤ,
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) *
            starRingEnd ℂ (Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) =
        if m = n then 1 else 0) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      ((Real.pi)⁻¹ *
          ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x) =
        if m = n then 1 else 0) ∧
      ((Real.pi)⁻¹ *
          ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x) =
        if m = n then 1 else 0) ∧
      (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * x) * Real.sin ((n : ℝ) * x) = 0)) := by
  sorry

end OMA.S_mo_344465
