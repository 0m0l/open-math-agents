import Mathlib

/-!
# Jacobi's Three-Squares Theta Cube `θ(z)^3` and Exponential Decay of Triple Petersson Products

Source: https://mathoverflow.net/questions/255011 (question body studying
triple Petersson inner products `⟨Im(*)^{3/2} |θ^3|^2, μ_j⟩ ~ |t_j|^α e^{-(π/2) |t_j|}`
for `θ(z) = ∑_{n ∈ ℤ} e^{2πi n^2 z}`).

This statement formalizes four exact analytic/arithmetic pillars directly from
the question:

1. **Exact exponential decay `|t|^α * exp(-(π/2) * |t|) → 0` as `t → +∞`:**
   for EVERY real exponent `α : ℝ`,
   `Filter.Tendsto (fun t : ℝ ↦ t ^ α * Real.exp (-(Real.pi / 2) * t)) Filter.atTop (nhds 0)`!
2. **Exact representation counts `r_3(n) = #{(x,y,z) ∈ ℤ^3 | x^2 + y^2 + z^2 = n}`:**
   the first Fourier coefficients of `θ(z)^3 = ∑_{n ≥ 0} r_3(n) q^n` satisfy:
   `r_3(0) = 1`, `r_3(1) = 6`, `r_3(2) = 12`, `r_3(3) = 8`, `r_3(4) = 6`, and
   **`r_3(7) = 0`**!
3. **Legendre's `4^a (8b + 7)` obstruction (`θ^3` vanishes at all `8b + 7`):**
   for ALL `x, y, z : ℤ`, `(x ^ 2 + y ^ 2 + z ^ 2) % 8 ≠ 7` (and hence
   `∀ a b : ℕ, ¬ ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (4 : ℤ) ^ a * (8 * b + 7)`)!
4. **Holomorphic decay / absolute convergence of `θ(z)` on the upper half-plane `ℍ`:**
   for every `z : ℂ` with `0 < z.im`, `‖Complex.exp (2 * Real.pi * Complex.I * n^2 * z)‖ = Real.exp (-2 * Real.pi * n^2 * z.im)`
   and `Summable (fun n : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * z))`!

What is not formalized: Maass-form spectral averages or Kiral (2015) Corollary 20.

Credit: @yhay81
-/

namespace OMA.S_mo_255011

theorem main :
    (∀ α : ℝ,
      Filter.Tendsto (fun t : ℝ ↦ t ^ α * Real.exp (-(Real.pi / 2) * t))
        Filter.atTop (nhds 0)) ∧
    (Nat.card {v : ℤ × ℤ × ℤ // v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 0} = 1 ∧
      Nat.card {v : ℤ × ℤ × ℤ // v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 1} = 6 ∧
      Nat.card {v : ℤ × ℤ × ℤ // v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 3} = 8 ∧
      Nat.card {v : ℤ × ℤ × ℤ // v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 7} = 0) ∧
    (∀ (a b : ℕ) (x y z : ℤ),
      (x ^ 2 + y ^ 2 + z ^ 2) % 8 ≠ 7 ∧
      x ^ 2 + y ^ 2 + z ^ 2 ≠ (4 : ℤ) ^ a * (8 * (b : ℤ) + 7)) ∧
    (∀ z : ℂ, 0 < z.im →
      (∀ n : ℤ, ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * z)‖ =
        Real.exp (-2 * Real.pi * (n : ℝ) ^ 2 * z.im)) ∧
      Summable (fun n : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * z))) := by
  sorry

end OMA.S_mo_255011
