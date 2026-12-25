import Mathlib

/-!
# Hermite–Einstein condition, slope stability seesaw, and Frobenius energy minimum

Source: https://mathoverflow.net/q/383631 (question body: Kobayashi–Hitchin
correspondence on compact Kähler manifolds, Hermite–Einstein equation
`i Λ_ω F_∇ = λ Id_E`, topological determination of `λ`, and `μ`-polystability
as a direct sum of `μ`-stable bundles of equal slope `μ(E_i) = μ(E)`).

Formalized results:
1. Slope seesaw property for short exact sequences (`r₁, r₂ > 0`,
   `r = r₁ + r₂`, `d = d₁ + d₂`, `μ = d / r`):
   `μ(S) < μ(E) ↔ μ(E) < μ(Q)`, `μ(S) = μ(E) ↔ μ(E) = μ(Q)`, and
   `μ(S) > μ(E) ↔ μ(E) > μ(Q)`.
2. Polystable direct-sum slope identity:
   given `k ≥ 1` summands of positive ranks `r_i > 0` and degrees `d_i` all
   having equal slope `d_i / r_i = c`, the direct sum `(∑ r_i, ∑ d_i)` has
   exact slope `(∑ d_i) / (∑ r_i) = c`!
3. Topological determination and Frobenius-norm minimization of the
   Hermite–Einstein constant `λ`:
   for any `r × r` Hermitian matrix `A` (`r ≥ 1`) representing `i Λ_ω F_∇`:
   - If `A = λ • I_r`, then `tr(A) = r * λ`, hence `λ = (tr A).re / r`
     (uniquely determined by the first Chern degree!).
   - For ANY Hermitian `A` and ANY real scalar `μ`, writing
     `‖M‖_F² = (tr(Mᴴ * M)).re`:
     `‖A‖_F² = ‖A - (tr A).re / r • I_r‖_F² + ((tr A).re)² / r ≥ ((tr A).re)² / r`,
     with equality **if and only if** `A` satisfies the exact Hermite–Einstein
     equation **`A = ((tr A).re / r) • I_r`**! (Exact Yang–Mills / Donaldson
     functional lower bound and rigidity!)

Not formalized: Uhlenbeck–Yau / Donaldson proof of the Kobayashi–Hitchin
correspondence on compact Kähler or almost-complex manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_383631

/-- Squared Frobenius norm `Re(tr(Mᴴ M))` of an `r × r` complex matrix. -/
def frobSq (r : ℕ) (M : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  (Matrix.conjTranspose M * M).trace.re

/-- Slope seesaw property for short exact sequences, direct-sum slope equality for polystable bundles, uniqueness of the Hermite–Einstein constant `λ`, and exact Frobenius-norm lower bound and rigidity characterizing `A = λ I`. -/
theorem main : (∀ r₁ r₂ d₁ d₂ : ℝ, 0 < r₁ → 0 < r₂ → let μ₁ := d₁ / r₁; let μ₂ := d₂ / r₂; let μ := (d₁ + d₂) / (r₁ + r₂); (μ₁ < μ ↔ μ < μ₂) ∧ (μ₁ = μ ↔ μ = μ₂) ∧ (μ < μ₁ ↔ μ₂ < μ)) ∧ (∀ (k : ℕ) (r d : Fin k → ℝ) (c : ℝ), 0 < k → (∀ i, 0 < r i) → (∀ i, d i / r i = c) → (∑ i : Fin k, d i) / (∑ i : Fin k, r i) = c) ∧ (∀ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℂ) (lam : ℝ), 0 < r → (A = (lam : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) → lam = A.trace.re / (r : ℝ))) ∧ (∀ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℂ), 0 < r → A.IsHermitian → let lam := A.trace.re / (r : ℝ); frobSq r A = frobSq r (A - (lam : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) + A.trace.re ^ 2 / (r : ℝ) ∧ A.trace.re ^ 2 / (r : ℝ) ≤ frobSq r A ∧ (frobSq r A = A.trace.re ^ 2 / (r : ℝ) ↔ A = (lam : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ))) := by sorry

end OMA.S_mo_383631
