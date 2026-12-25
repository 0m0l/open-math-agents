import Mathlib

/-!
# Wan–Au harmonic map PDE `Δ w = e^{2w} - |φ|² e^{-2w}` from `ℂ` to `ℍ`

Source: https://mathoverflow.net/q/446578 (question body: Wan–Au 1994 PDE
`Δ w = e^{2w} - |φ|² e^{-2w}` governing harmonic diffeomorphisms `u : ℂ → ℍ`
with holomorphic Hopf differential `φ dz²`, especially monomial differentials
`φ(z) = z^k`, `k ≥ 1`).

Formalized results:
1. Monotonicity and interior maximum-principle comparison for the Wan–Au PDE:
   for every `a ≥ 0`, `w ↦ e^{2w} - a e^{-2w}` is strictly increasing; and for
   any `C²` functions `w₁, w₂ : ℝ × ℝ → ℝ`, if `w₁ - w₂` attains a local
   maximum at `(x₀, y₀)` where `Δ w₁ ≥ e^{2 w₁} - a e^{-2 w₁}` (subsolution)
   and `Δ w₂ ≤ e^{2 w₂} - a e^{-2 w₂}` (supersolution), then
   `w₁ (x₀, y₀) ≤ w₂ (x₀, y₀)`.
2. Exact constant solution for nonzero constant Hopf differential `φ₀ ∈ ℂ`:
   `w = (1 / 2) log ‖φ₀‖` satisfies `Δ w = 0 = e^{2w} - ‖φ₀‖² e^{-2w}`
   everywhere.
3. Exact monomial solution / asymptotic barrier for `φ(z) = z^k` (`k ≥ 1`):
   away from the origin `(x, y) ≠ (0, 0)`,
   `w_k(x, y) = (k / 4) log(x² + y²)` satisfies both `Δ w_k = 0` and
   `e^{2 w_k} - (x² + y²)^k e^{-2 w_k} = 0`, hence solves the Wan–Au PDE
   identically on `ℂ \ {0}`.
4. Gaussian curvature sign criterion: for any solution of
   `Δ w = e^{2w} - a e^{-2w}` (`a > 0`), the curvature expression
   `K = -e^{-2w} Δ w` equals `-1 + a e^{-4w}`, so `K < 0 ↔ (1 / 4) log a < w`,
   and `K = 0` along the monomial barrier `w_k`.

Not formalized: global existence/uniqueness of complete harmonic
diffeomorphisms `ℂ → ℍ` solving the PDE with `K < 0` everywhere (Wan–Au 1994).

Credit: @yhay81
-/

namespace OMA.S_mo_446578

/-- 2D Euclidean Laplacian `∂_{xx} f + ∂_{yy} f`. -/
noncomputable def lap2 (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun s => deriv (fun t => f t y) s) x + deriv (fun s => deriv (fun t => f x t) s) y

/-- Wan–Au reaction term `e^{2w} - a e^{-2w}` (with `a = |φ|²`). -/
noncomputable def wanAuRhs (a w : ℝ) : ℝ :=
  Real.exp (2 * w) - a * Real.exp (-2 * w)

/-- Monotonicity and local maximum-principle comparison for the Wan–Au PDE, exact constant and monomial `φ = z^k` solutions on `ℂ \ {0}`, and Gaussian curvature negativity criterion. -/
theorem main : (∀ (a w₁ w₂ : ℝ), 0 ≤ a → w₁ < w₂ → wanAuRhs a w₁ < wanAuRhs a w₂) ∧ (∀ (a : ℝ) (w₁ w₂ : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ), 0 ≤ a → ContDiff ℝ 2 (fun t => w₁ t y₀) → ContDiff ℝ 2 (fun t => w₂ t y₀) → ContDiff ℝ 2 (fun t => w₁ x₀ t) → ContDiff ℝ 2 (fun t => w₂ x₀ t) → IsLocalMax (fun t => w₁ t y₀ - w₂ t y₀) x₀ → IsLocalMax (fun t => w₁ x₀ t - w₂ x₀ t) y₀ → wanAuRhs a (w₁ x₀ y₀) ≤ lap2 w₁ x₀ y₀ → lap2 w₂ x₀ y₀ ≤ wanAuRhs a (w₂ x₀ y₀) → w₁ x₀ y₀ ≤ w₂ x₀ y₀) ∧ (∀ φ₀ : ℂ, φ₀ ≠ 0 → let w : ℝ → ℝ → ℝ := fun _ _ => Real.log ‖φ₀‖ / 2; ∀ x y : ℝ, lap2 w x y = wanAuRhs (‖φ₀‖ ^ 2) (w x y)) ∧ (∀ (k : ℕ) (x y : ℝ), x ^ 2 + y ^ 2 ≠ 0 → let w : ℝ → ℝ → ℝ := fun p q => (k : ℝ) / 4 * Real.log (p ^ 2 + q ^ 2); lap2 w x y = 0 ∧ wanAuRhs ((x ^ 2 + y ^ 2) ^ k) (w x y) = 0 ∧ lap2 w x y = wanAuRhs ((x ^ 2 + y ^ 2) ^ k) (w x y)) ∧ (∀ (a w lap : ℝ), 0 < a → lap = wanAuRhs a w → -Real.exp (-2 * w) * lap = -1 + a * Real.exp (-4 * w) ∧ (-Real.exp (-2 * w) * lap < 0 ↔ Real.log a / 4 < w)) := by sorry

end OMA.S_mo_446578
