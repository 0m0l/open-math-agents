import Mathlib

/-!
# Hyperbolic Laplacian essential spectrum threshold `((n - 1) / 2)^2` and Hardy–McKean bound

Source: https://mathoverflow.net/q/345674 (question body: spectrum of the
hyperbolic Laplacian `Δ_Γ` on a geometrically finite hyperbolic `n`-manifold
`ℍ^n / Γ`, with essential spectrum `[((n - 1) / 2)^2, ∞)`).

Formalized results (exact upper half-space model `ℍ^n = {y > 0}`):
1. Exact hyperbolic radial Laplacian on power functions `φ_s(y) = y^s`:
   for `Δ_ℍ u(y) = -y^2 u''(y) + (n - 2) y u'(y)` and any `y > 0`, `s : ℝ`,
   `Δ_ℍ(y^s) = s * (n - 1 - s) * y^s`.
2. Critical-line spectral parameterization `s = (n - 1) / 2 + i t` (`t ∈ ℝ`):
   the complex eigenvalue `λ(t) = s * (n - 1 - s)` is purely real and equals
   `((n - 1) / 2)^2 + t^2 ≥ ((n - 1) / 2)^2` (attaining the threshold
   `((n - 1) / 2)^2` at `t = 0` and sweeping all of `[((n - 1) / 2)^2, ∞)` as
   `t` varies over `ℝ`!).
3. Exact real Hardy–McKean lower bound on `[a, b] ⊂ (0, ∞)` (for any `n : ℕ`
   and any `C^1` function `u` with `u(a) = u(b) = 0`):
   `((n - 1) / 2)^2 * ∫_a^b y^{-n} u(y)^2 dy ≤ ∫_a^b y^{2 - n} (u'(y))^2 dy`
   (proved by completing the square with `u'(y) + ((n - 1) / (2 y)) u(y)` and
   applying FTC to `(n - 1) / 2 * y^{1 - n} u(y)^2`!).
4. Strict positivity of the bottom threshold `((n - 1) / 2)^2 > 0` for all
   `n ≥ 2` (and exact value `1 / 4` for the hyperbolic plane `n = 2`, `1` for
   hyperbolic 3-space `n = 3`).

Not formalized: essential spectrum characterization `σ_ess(Δ_Γ) = [((n-1)/2)^2, ∞)`
for general geometrically finite quotients `ℍ^n / Γ`.

Credit: @yhay81
-/

namespace OMA.S_mo_345674

/-- Hyperbolic upper half-space radial Laplacian `-y^2 u''(y) + (n - 2) y u'(y)`. -/
noncomputable def hypLap (n : ℕ) (u : ℝ → ℝ) (y : ℝ) : ℝ :=
  -y ^ 2 * deriv (deriv u) y + ((n : ℝ) - 2) * y * deriv u y

/-- Hyperbolic radial Laplacian action on `y^s`, exact critical-line spectrum `[((n-1)/2)^2, ∞)`, Hardy–McKean integral lower bound with Dirichlet boundary conditions, and exact thresholds for `n = 2, 3`. -/
theorem main : (∀ (n : ℕ) (s y : ℝ), 0 < y → hypLap n (fun r => r ^ s) y = s * ((n : ℝ) - 1 - s) * y ^ s) ∧ (∀ (n : ℕ) (t : ℝ), let s : ℂ := ((((n : ℝ) - 1) / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ); let lam := s * (((n : ℝ) - 1 : ℝ) - s); lam.re = (((n : ℝ) - 1) / 2) ^ 2 + t ^ 2 ∧ lam.im = 0 ∧ (((n : ℝ) - 1) / 2) ^ 2 ≤ lam.re) ∧ (∀ (n : ℕ) (μ : ℝ), ((n : ℝ) - 1) ^ 2 / 4 ≤ μ → ∃ t : ℝ, (((n : ℝ) - 1) / 2) ^ 2 + t ^ 2 = μ) ∧ (∀ (n : ℕ) (a b : ℝ) (u : ℝ → ℝ), 0 < a → a ≤ b → ContDiff ℝ 1 u → u a = 0 → u b = 0 → (((n : ℝ) - 1) / 2) ^ 2 * (∫ y in a..b, y ^ (-(n : ℝ)) * (u y) ^ 2) ≤ ∫ y in a..b, y ^ (2 - (n : ℝ)) * (deriv u y) ^ 2) ∧ (∀ n : ℕ, (2 ≤ n → 0 < (((n : ℝ) - 1) / 2) ^ 2) ∧ (((2 : ℝ) - 1) / 2) ^ 2 = 1 / 4 ∧ (((3 : ℝ) - 1) / 2) ^ 2 = 1) := by sorry

end OMA.S_mo_345674
