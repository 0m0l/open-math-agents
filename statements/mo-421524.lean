import Mathlib

/-!
# Semilinear Frobenius `σ`-Conjugation: Invariance of `‖det‖` and Non-Invariance of Trace

Source: https://mathoverflow.net/questions/421524 (comment noting that Frobenius
on crystalline cohomology is semi-linear over `Frac(W(k))`, so its eigenvalues
are not well-defined, while the `p`-adic valuations of eigenvalues / Newton
polygon endpoint remain well-defined).

This statement formalizes both exact facts for any normed field `K` and any
isometric field automorphism `σ : K ≃+* K` (`∀ x, ‖σ x‖ = ‖x‖`):
1. **Endpoint valuation invariance under `σ`-conjugation:**
   for any `n : ℕ`, any `A : Matrix (Fin n) (Fin n) K`, and any invertible
   change-of-basis matrix `P : Matrix.GeneralLinearGroup (Fin n) K`,
   `((P⁻¹ : Matrix (Fin n) (Fin n) K) * A * (P : Matrix (Fin n) (Fin n) K).map σ).det = P.1.det⁻¹ * A.det * σ P.1.det`,
   and therefore
   `‖((P⁻¹ : Matrix (Fin n) (Fin n) K) * A * (P : Matrix (Fin n) (Fin n) K).map σ).det‖ = ‖A.det‖`.
2. **Non-invariance of ordinary eigenvalues / trace under `σ`-conjugation:**
   there exist a field `K`, an involutive ring automorphism `σ : K ≃+* K`,
   a `1 × 1` matrix `A : Matrix (Fin 1) (Fin 1) K`, and `P : GL(1, K)` such that
   `(P⁻¹ * A * P.map σ).trace ≠ A.trace` (explicitly on `K = ℂ`, `σ = conj`,
   `A = !![1]`, `P = !![I]`, where `P⁻¹ A σ(P) = !![-1] ≠ !![1]`).
3. **Semilinear composition formula:**
   for any `σ`-semilinear map `F : V → V` (`F (a • v) = σ a • F v`) and any
   `a : K`, `F (F (a • v)) = σ (σ a) • F (F v)`.

What is not formalized: crystalline cohomology, Dieudonne-Manin classification,
or Newton polygon convexity.

Credit: @yhay81
-/

namespace OMA.S_mo_421524

theorem main : (∀ (K : Type) [NormedField K] (σ : K ≃+* K), (∀ x : K, ‖σ x‖ = ‖x‖) → ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K) (P : Matrix.GeneralLinearGroup (Fin n) K), ((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) K).1 * A * P.1.map σ).det = P.1.det⁻¹ * A.det * σ P.1.det ∧ ‖((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) K).1 * A * P.1.map σ).det‖ = ‖A.det‖) ∧ (∃ (K : Type) (_ : NormedField K) (σ : K ≃+* K) (_ : ∀ x : K, ‖σ x‖ = ‖x‖) (A : Matrix (Fin 1) (Fin 1) K) (P : Matrix.GeneralLinearGroup (Fin 1) K), ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 1) K).1 * A * P.1.map σ).trace ≠ A.trace) ∧ (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (σ : K ≃+* K) (F : V → V), (∀ a v, F (a • v) = σ a • F v) → ∀ a v, F (F (a • v)) = σ (σ a) • F (F v)) := by sorry

end OMA.S_mo_421524
