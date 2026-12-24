import Mathlib

/-!
# Threefold Riesz projection interpolation inequality

Source: https://numdam.org/item/AST_1985__131__279_0.pdf#page=5
Credit: @SkylerIreland

Let `K` be the threefold Riesz projection on `𝕋³` (retaining Fourier indices whose three
coordinates are nonnegative). Is it true that for every `1 < p < q < ∞` and every `θ` with
`1/p = θ + (1 - θ)/q` there is a constant `C = C(p, q) > 0` such that
`‖K[a]‖_{L^p(𝕋³)} ≤ C ‖a‖_{L^1(𝕋³)}^θ ‖K[a]‖_{L^q(𝕋³)}^(1-θ)` for every finite Fourier polynomial `a`
on `𝕋³`?

A finite Fourier polynomial is given by finitely supported coefficients `c : ℤ³ →₀ ℂ`, as
`a(x) = ∑_k c_k e^{2πi k·x}` on `𝕋³ = [0, 1]³`; `K` keeps the coefficients of the indices `k` with
`k₁, k₂, k₃ ≥ 0`. `L^p` norms are taken for Lebesgue measure on `[0, 1]³`.
-/

namespace OMA.S_threefold_riesz_projection_interpolation_inequality_p_0102

/-- The Fourier polynomial with coefficients `c`, at `x ∈ [0, 1]³`. -/
noncomputable def poly (c : (Fin 3 → ℤ) →₀ ℂ) (x : Fin 3 → ℝ) : ℂ :=
  ∑ k ∈ c.support, c k * Complex.exp (2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * (x i : ℂ))

/-- The threefold Riesz projection: keep the indices with three nonnegative coordinates. -/
noncomputable def K (c : (Fin 3 → ℤ) →₀ ℂ) : (Fin 3 → ℤ) →₀ ℂ :=
  c.filter fun k => ∀ i, 0 ≤ k i

/-- `‖f‖_{L^p(𝕋³)} = (∫_{[0,1]³} |f|^p)^(1/p)`. -/
noncomputable def Lp (p : ℝ) (f : (Fin 3 → ℝ) → ℂ) : ℝ :=
  (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖f x‖ ^ p) ^ (1 / p)

theorem main : ∀ p q θ : ℝ, 1 < p → p < q → 1 / p = θ + (1 - θ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ c : (Fin 3 → ℤ) →₀ ℂ,
      Lp p (poly (K c)) ≤ C * Lp 1 (poly c) ^ θ * Lp q (poly (K c)) ^ (1 - θ) := by
  sorry

end OMA.S_threefold_riesz_projection_interpolation_inequality_p_0102
