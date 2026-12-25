import Mathlib

/-!
# Hyperbolic `GL₂` Centralizer, Unipotent Conjugation, and Weyl Discriminant Factor

Source: https://mathoverflow.net/questions/386967 (question body on the
hyperbolic term and weighted orbital integrals in the trace formula for `GL(2)`).

This statement formalizes three exact matrix identities underlying the
hyperbolic orbital integral on `GL₂`:
1. **Centralizer of a regular hyperbolic element:**
   for any field `K` and any `t₁, t₂ : K` with `t₁ ≠ t₂`, a matrix
   `M : Matrix (Fin 2) (Fin 2) K` commutes with `!![t₁, 0; 0, t₂]` if and only
   if `M` is diagonal (`M 0 1 = 0 ∧ M 1 0 = 0`).
2. **Unipotent conjugation formula (Jacobian `t₂ - t₁`):**
   for any commutative ring `R` and any `t₁, t₂, u : R`,
   `!![1, u; 0, 1] * !![t₁, 0; 0, t₂] * !![1, -u; 0, 1] = !![t₁, u * (t₂ - t₁); 0, t₂]`.
3. **Weyl discriminant formula & `GL₂`-conjugacy invariance:**
   for any field `K` and `t : K` with `t ≠ 0`, the discriminant of
   `diag(t, t⁻¹)` satisfies `(t - t⁻¹) ^ 2 = (t + t⁻¹) ^ 2 - 4`, and for any
   `A : Matrix (Fin 2) (Fin 2) K`, `A.trace ^ 2 - 4 * A.det` is invariant under
   conjugation `g * A * g⁻¹` (`g : Matrix.GeneralLinearGroup (Fin 2) K`).

What is not formalized: Arthur's truncation operator, height functions on
`GL₂(𝔸)`, or the Eichler-Selberg trace formula.

Credit: @yhay81
-/

namespace OMA.S_mo_386967

theorem main : (∀ (K : Type) [Field K] (t₁ t₂ : K), t₁ ≠ t₂ → ∀ M : Matrix (Fin 2) (Fin 2) K, M * !![t₁, 0; 0, t₂] = !![t₁, 0; 0, t₂] * M ↔ M 0 1 = 0 ∧ M 1 0 = 0) ∧ (∀ (R : Type) [CommRing R] (t₁ t₂ u : R), (!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) R) * !![t₁, 0; 0, t₂] * !![1, -u; 0, 1] = !![t₁, u * (t₂ - t₁); 0, t₂]) ∧ (∀ (K : Type) [Field K] (t : K), t ≠ 0 → (t - t⁻¹) ^ 2 = (t + t⁻¹) ^ 2 - 4) ∧ (∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K) (g : Matrix.GeneralLinearGroup (Fin 2) K), (g.1 * A * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K).1).trace ^ 2 - 4 * (g.1 * A * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K).1).det = A.trace ^ 2 - 4 * A.det) := by sorry

end OMA.S_mo_386967
