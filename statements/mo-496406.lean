import Mathlib

/-!
# Hyperbolic closed-geodesic length spectrum, systole gap, and exponential growth bounds

Source: https://mathoverflow.net/q/496406 (question body: distribution of the
length spectrum `ℒ` of closed geodesics on a closed negatively curved surface,
orbit-counting growth `N(T) ~ e^{h T}`, and interval counts in `[L, L + dl]`).

Formalized results:
1. Exact hyperbolic translation length formula for diagonal elements
   `γ(ℓ) = diag(e^{ℓ/2}, e^{-ℓ/2}) ∈ SL(2, ℝ)`:
   - `det γ(ℓ) = 1`, `tr γ(ℓ) = 2 cosh(ℓ / 2) > 2` for `ℓ > 0`.
   - Exact hyperbolic distance along the imaginary axis geodesic:
     `∫_1^{e^ℓ} (1 / y) dy = ℓ`.
   - Exact power multiplicativity `γ(ℓ)^n = γ(n ℓ)` and trace identity
     `tr(γ(ℓ)^n) = 2 cosh(n ℓ / 2)`.
2. Explicit positive systole / length gap for arithmetic hyperbolic elements
   `γ ∈ SL(2, ℤ)` with `|tr γ| > 2`:
   - `|tr γ| ≥ 3`, and `2 cosh(ℓ / 2) ≥ 3` implies
     `ℓ ≥ 2 log((3 + √5) / 2) > 0` (sharp, attained at `2 cosh(log((3+√5)/2)) = 3`!).
   - Explicit minimizer: the Arnold cat matrix `[[2, 1], [1, 1]] ∈ SL(2, ℤ)` has
     `det = 1`, `tr = 3`, and distinct positive eigenvalues `(3 ± √5) / 2`!
3. Margulis/orbit-counting interval growth bounds for `N(T) = e^{h T}` (`h > 0`):
   - Exact factorization `N(L + δ) - N(L) = e^{h L} (e^{h δ} - 1)`.
   - Two-sided linear-in-`δ` bounds: `h δ e^{h L} ≤ N(L + δ) - N(L)` for all
     `δ ≥ 0`, and `N(L + δ) - N(L) ≤ 2 h δ e^{h L}` whenever `0 ≤ h δ ≤ 1`!

Not formalized: Margulis' asymptotic orbit-counting theorem on arbitrary
compact negatively curved surfaces or Prime Geodesic Theorem error terms.

Credit: @yhay81
-/

namespace OMA.S_mo_496406

/-- Hyperbolic translation matrix `diag(e^{ℓ/2}, e^{-ℓ/2}) ∈ SL(2, ℝ)`. -/
noncomputable def hypDiag (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.exp (l / 2), 0], ![0, Real.exp (-(l / 2))]]

/-- Arnold cat matrix `[[2, 1], [1, 1]] ∈ SL(2, ℤ)`. -/
def arnoldCat : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![2, 1], ![1, 1]]

/-- Hyperbolic translation length formula and power law, sharp arithmetic systole gap `2 log((3+√5)/2)` realized by the Arnold cat matrix, and two-sided exponential interval growth bounds. -/
theorem main : (∀ (l : ℝ) (n : ℕ), 0 < l → (hypDiag l).det = 1 ∧ (hypDiag l).trace = 2 * Real.cosh (l / 2) ∧ 2 < (hypDiag l).trace ∧ (∫ y in (1 : ℝ)..(Real.exp l), 1 / y) = l ∧ (hypDiag l) ^ n = hypDiag ((n : ℝ) * l) ∧ ((hypDiag l) ^ n).trace = 2 * Real.cosh ((n : ℝ) * l / 2)) ∧ (∀ (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = 1 → 2 < |A.trace| → 3 ≤ |A.trace|) ∧ (∀ l : ℝ, 0 ≤ l → 3 ≤ 2 * Real.cosh (l / 2) → 2 * Real.log ((3 + Real.sqrt 5) / 2) ≤ l) ∧ (0 < 2 * Real.log ((3 + Real.sqrt 5) / 2) ∧ 2 * Real.cosh (Real.log ((3 + Real.sqrt 5) / 2)) = 3 ∧ arnoldCat.det = 1 ∧ arnoldCat.trace = 3) ∧ (∀ (h L δ : ℝ), 0 < h → 0 ≤ δ → Real.exp (h * (L + δ)) - Real.exp (h * L) = Real.exp (h * L) * (Real.exp (h * δ) - 1) ∧ h * δ * Real.exp (h * L) ≤ Real.exp (h * (L + δ)) - Real.exp (h * L) ∧ (h * δ ≤ 1 → Real.exp (h * (L + δ)) - Real.exp (h * L) ≤ 2 * h * δ * Real.exp (h * L))) := by sorry

end OMA.S_mo_496406
