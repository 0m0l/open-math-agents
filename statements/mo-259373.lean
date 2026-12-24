import Mathlib

/-!
# Hyperbolic Space Laplacian Spectrum, Selberg 1/4 Threshold, and McKean Inequality

Source: https://mathoverflow.net/questions/259373
(Question body: locally symmetric spaces `M = Gamma \ X` of non-compact type, Laplacian spectrum
with discrete eigenvalues `0 = lambda_0 < ... < lambda_r < a^2` below the continuous spectrum
`[a^2, infinity)`, and `a^2 = 1/4` for hyperbolic surfaces as in the Selberg 1/4 conjecture.)

What is formalized here (exact upper-half-space `H^n` spectral calculus and McKean lower bound):
1. Radial Laplace-Beltrami operator on hyperbolic `n`-space `H^n` (`g = y^{-2}(dx^2 + dy^2)`):
   `hypLap n u y = -y^2 u''(y) + (n - 2) y u'(y)` (so `hypLap 2 u y = -y^2 u''(y)`).
   - Action on power modes `y^s` (`y > 0`):
     `hypLap n (fun y => y^s) y = s * (n - 1 - s) * y^s = (((n - 1)/2)^2 - (s - (n - 1)/2)^2) * y^s`.
   - At `n = 2` (`H^2`): `s(1 - s) = 1/4 - (s - 1/2)^2 <= 1/4`, strictly `< 1/4` iff `s != 1/2`.
   - Generalized continuous-spectrum eigenfunctions `y^{(n-1)/2} cos(t log y)` satisfy
     `hypLap n phi y = (((n - 1)/2)^2 + t^2) * phi y` for all `y > 0` and `t : R`
     (giving `[1/4, infinity)` at `n = 2`).
2. `L^2` integrability dichotomy for `y^s` in the hyperbolic volume `y^{-n} dy` on `(T, infinity)` (`T > 0`):
   - `IntegrableOn (fun y => y^{-n} * (y^s)^2) (Set.Ioi T)` iff `s < (n - 1) / 2`.
   - When `s < (n - 1) / 2`, the exact integral equals `T^{2s - n + 1} / (n - 1 - 2s)`.
   - In particular, `s = (n - 1) / 2` (Selberg threshold `s = 1/2` for `H^2`) fails `L^2(Ioi T, y^{-n} dy)`.
3. Sharp McKean spectral-gap inequality on `[a, b]` (`0 < a <= b`, `n >= 2`):
   - Exact integration-by-parts identity for `C^1` `u` with `u a = 0`:
     `(n - 1) * int_a^b y^{-n} u(y)^2 dy = -b^{1-n} u(b)^2 + 2 * int_a^b y^{1-n} u(y) u'(y) dy`.
   - Sharp McKean bound:
     `((n - 1)^2 / 4) * int_a^b y^{-n} u(y)^2 dy <= int_a^b y^{2-n} (u'(y))^2 dy`
     (in particular `(1/4) * int_a^b y^{-2} u(y)^2 dy <= int_a^b (u'(y))^2 dy` for `H^2`).

What is NOT formalized:
- Existence of concrete finite-volume hyperbolic surfaces with small eigenvalues `0 < lambda_1 < 1/4`
  or the Bergeron-Clozel theorem mentioned in the comments.

Credit: @yhay81
-/

namespace OMA.S_mo_259373

open Filter MeasureTheory

noncomputable def hypLap (n : ℕ) (u : ℝ → ℝ) (y : ℝ) : ℝ :=
  -(y ^ 2) * deriv (deriv u) y + ((n : ℝ) - 2) * y * deriv u y

theorem main : (∀ (n : ℕ) (s t y : ℝ), 0 < y → hypLap n (fun r => r ^ s) y = s * ((n : ℝ) - 1 - s) * y ^ s ∧ s * ((n : ℝ) - 1 - s) = (((n : ℝ) - 1) / 2) ^ 2 - (s - ((n : ℝ) - 1) / 2) ^ 2 ∧ hypLap n (fun r => r ^ (((n : ℝ) - 1) / 2) * Real.cos (t * Real.log r)) y = ((((n : ℝ) - 1) / 2) ^ 2 + t ^ 2) * (y ^ (((n : ℝ) - 1) / 2) * Real.cos (t * Real.log y)) ∧ s * (1 - s) ≤ 1 / 4 ∧ (s * (1 - s) < 1 / 4 ↔ s ≠ 1 / 2)) ∧ (∀ (n : ℕ) (s T : ℝ), 0 < T → (IntegrableOn (fun y => y ^ (-(n : ℝ)) * (y ^ s) ^ 2) (Set.Ioi T) volume ↔ s < ((n : ℝ) - 1) / 2) ∧ (s < ((n : ℝ) - 1) / 2 → ∫ y in Set.Ioi T, y ^ (-(n : ℝ)) * (y ^ s) ^ 2 = T ^ (2 * s - (n : ℝ) + 1) / ((n : ℝ) - 1 - 2 * s))) ∧ (∀ (n : ℕ) (u : ℝ → ℝ) (a b : ℝ), 2 ≤ n → ContDiff ℝ 1 u → 0 < a → a ≤ b → u a = 0 → ((n : ℝ) - 1) * ∫ y in a..b, y ^ (-(n : ℝ)) * (u y) ^ 2 = -b ^ (1 - (n : ℝ)) * (u b) ^ 2 + 2 * ∫ y in a..b, y ^ (1 - (n : ℝ)) * u y * deriv u y ∧ (((n : ℝ) - 1) ^ 2 / 4) * ∫ y in a..b, y ^ (-(n : ℝ)) * (u y) ^ 2 ≤ ∫ y in a..b, y ^ (2 - (n : ℝ)) * (deriv u y) ^ 2) := by sorry

end OMA.S_mo_259373
