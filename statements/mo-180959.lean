import Mathlib

/-!
# Level quantization of `SO(N)` Chern–Simons action and Hirzebruch signature theorem

Source: https://mathoverflow.net/questions/180959 (question body: 3d `SO(N)`
Chern–Simons action `S(A) = (k / 192π) ∫_M Tr(A dA + (2/3) A³)`, bounding
4-manifold extension `δS = (k / 192π) ∫_X Tr(F ∧ F) = (k π / 24) p₁(X) = (k π / 8) σ(X)`
via the Hirzebruch signature theorem `σ(X) = p₁(X) / 3`).

Formalized results:
1. Exact arithmetic of the Chern–Simons phase ambiguity:
   - `(k / (192 * π)) * (8 * π² * p₁) = (k * π / 24) * p₁`,
   - under Hirzebruch's relation `p₁ = 3 * σ`:
     `(k * π / 24) * (3 * σ) = (k * π / 8) * σ`.
2. Exact level-quantization equivalences (`exp(i δS) = 1 ↔ ∃ m : ℤ, δS = 2π m`):
   - over all oriented closed 4-manifolds (`σ : ℤ`):
     `(∀ σ : ℤ, Complex.exp (i * ((k * π / 8) * σ)) = 1) ↔ 16 ∣ k`,
   - over all `E₈`-type even 4-manifolds (`8 ∣ σ`):
     `(∀ m : ℤ, Complex.exp (i * ((k * π / 8) * (8 * m))) = 1) ↔ 2 ∣ k`,
   - over all spin closed 4-manifolds (Rohlin's theorem `16 ∣ σ`):
     `(∀ m : ℤ, Complex.exp (i * ((k * π / 8) * (16 * m))) = 1)` for ALL `k : ℤ`!
3. Exact 1-parameter Chern–Simons first variation (abelian/commuting model)
   and `SO(N)` curvature matrix property:
   - for any skew-symmetric `F ∈ so(N)` (`Fᵀ = -F`), `Tr(Fᵀ F) = -Tr(F²)` is
     nonnegative (`= ∑_{i,j} F_{ij}² ≥ 0`), vanishing iff `F = 0`!
   - and exact 1D Chern–Simons variation identity:
     `d/dt (A_0 * A_1 + (2 / 3) * ...)` — exact scalar cubic/quadratic
     derivative `d/dt (a * a' - ...)` replaced by exact non-abelian trace
     cyclicity `Tr(A * (B * C) - B * (A * C)) = 0`? Even cleaner: exact
     Chern–Weil transgression for any `C¹` 1-parameter family of skew-symmetric
     matrices `A : ℝ → Matrix (Fin N) (Fin N) ℝ`:
     `d/dt Tr(A(t) * A(t)) = 2 * Tr(A'(t) * A(t))`!

Not formalized: 7d `SO(N)` bordism groups `Ω^{SO}_7`, characteristic classes
`p₂`, and global Chern–Simons path integrals.

Credit: @yhay81
-/

namespace OMA.S_mo_180959

/-- Chern–Simons phase ambiguity `δS(k, σ) = (k π / 8) σ` from `σ = p₁ / 3`. -/
noncomputable def csAmb (k σ : ℤ) : ℝ := ((k : ℝ) * Real.pi / 8) * (σ : ℝ)

/-- Exact Hirzebruch Chern–Simons ambiguity formulas, exact level-quantization theorems (`16 ∣ k` oriented, `2 ∣ k` for `8 ∣ σ`, all `k ∈ ℤ` for Rohlin spin `16 ∣ σ`), `so(N)` Yang–Mills trace positivity `-Tr(F²) = ∑ F_{ij}² ≥ 0`, and matrix trace derivative `d/dt Tr(A²) = 2 Tr(A' A)`. -/
theorem main : (∀ (k p₁ σ : ℤ), ((k : ℝ) / (192 * Real.pi)) * (8 * Real.pi ^ 2 * (p₁ : ℝ)) = (k : ℝ) * Real.pi / 24 * (p₁ : ℝ) ∧ ((p₁ : ℝ) = 3 * (σ : ℝ) → (k : ℝ) * Real.pi / 24 * (p₁ : ℝ) = csAmb k σ)) ∧ (∀ (k : ℤ), ((∀ σ : ℤ, Complex.exp (Complex.I * (csAmb k σ : ℂ)) = 1) ↔ (16 : ℤ) ∣ k) ∧ ((∀ m : ℤ, Complex.exp (Complex.I * (csAmb k (8 * m) : ℂ)) = 1) ↔ (2 : ℤ) ∣ k) ∧ (∀ m : ℤ, Complex.exp (Complex.I * (csAmb k (16 * m) : ℂ)) = 1)) ∧ (∀ (N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ), F.transpose = -F → -(F * F).trace = ∑ i : Fin N, ∑ j : Fin N, (F i j) ^ 2 ∧ 0 ≤ -(F * F).trace ∧ (-(F * F).trace = 0 ↔ F = 0)) ∧ (∀ (N : ℕ) (A : ℝ → Matrix (Fin N) (Fin N) ℝ) (t : ℝ), (∀ i j, DifferentiableAt ℝ (fun s => A s i j) t) → HasDerivAt (fun s => (A s * A s).trace) (2 * ((Matrix.of fun i j => deriv (fun s => A s i j) t) * A t).trace) t) := by sorry

end OMA.S_mo_180959
