import Mathlib

/-!
# Standard Parabolic Subgroup `P = M ⋉ U`, Levi Projection, and Unipotent Radical

Source: https://mathoverflow.net/questions/435249 (question body recalling
parabolic induction `I(G, P; σ₁, ..., σ_r)` for a standard parabolic subgroup
`P` of `GL_n` attached to a partition `n = n₁ + ... + n_r`).

This statement formalizes the exact matrix-group structure of the standard
parabolic `P` for any two-block partition `n₁ + n₂` over any commutative ring `R`:
1. **Closure under multiplication & determinant factorization:**
   for `A₁, A₂ : M_{n₁}(R)`, `D₁, D₂ : M_{n₂}(R)`, and `B₁, B₂ : M_{n₁ × n₂}(R)`,
   `Matrix.fromBlocks A₁ B₁ 0 D₁ * Matrix.fromBlocks A₂ B₂ 0 D₂ = Matrix.fromBlocks (A₁ * A₂) (A₁ * B₂ + B₁ * D₂) 0 (D₁ * D₂)`,
   and `(Matrix.fromBlocks A₁ B₁ 0 D₁).det = A₁.det * D₁.det`.
2. **Unipotent radical isomorphism (`U ≃+ M_{n₁ × n₂}(R)`):**
   `Matrix.fromBlocks 1 B₁ 0 1 * Matrix.fromBlocks 1 B₂ 0 1 = Matrix.fromBlocks 1 (B₁ + B₂) 0 1`,
   `det = 1`, and `(Matrix.fromBlocks 1 B 0 1)⁻¹ = Matrix.fromBlocks 1 (-B) 0 1`.
3. **Levi conjugation action on the unipotent radical:**
   `Matrix.fromBlocks A 0 0 D * Matrix.fromBlocks 1 B 0 1 * Matrix.fromBlocks A⁻¹ 0 0 D⁻¹ = Matrix.fromBlocks 1 (A * B * D⁻¹) 0 1`
   whenever `A * A⁻¹ = 1` and `D * D⁻¹ = 1` (exact semidirect product `P = M ⋉ U`).

What is not formalized: cuspidal automorphic representations, Eisenstein series,
or Borel-Jacquet parabolic induction.

Credit: @yhay81
-/

namespace OMA.S_mo_435249

theorem main : ∀ (R : Type) [CommRing R] (n₁ n₂ : ℕ), (∀ (A₁ A₂ : Matrix (Fin n₁) (Fin n₁) R) (D₁ D₂ : Matrix (Fin n₂) (Fin n₂) R) (B₁ B₂ : Matrix (Fin n₁) (Fin n₂) R), Matrix.fromBlocks A₁ B₁ 0 D₁ * Matrix.fromBlocks A₂ B₂ 0 D₂ = Matrix.fromBlocks (A₁ * A₂) (A₁ * B₂ + B₁ * D₂) 0 (D₁ * D₂) ∧ (Matrix.fromBlocks A₁ B₁ 0 D₁).det = A₁.det * D₁.det) ∧ (∀ (B₁ B₂ : Matrix (Fin n₁) (Fin n₂) R), Matrix.fromBlocks (1 : Matrix (Fin n₁) (Fin n₁) R) B₁ 0 (1 : Matrix (Fin n₂) (Fin n₂) R) * Matrix.fromBlocks 1 B₂ 0 1 = Matrix.fromBlocks 1 (B₁ + B₂) 0 1 ∧ (Matrix.fromBlocks (1 : Matrix (Fin n₁) (Fin n₁) R) B₁ 0 (1 : Matrix (Fin n₂) (Fin n₂) R)).det = 1) ∧ (∀ (A Ai : Matrix (Fin n₁) (Fin n₁) R) (D Di : Matrix (Fin n₂) (Fin n₂) R) (B : Matrix (Fin n₁) (Fin n₂) R), A * Ai = 1 → D * Di = 1 → Matrix.fromBlocks A 0 0 D * Matrix.fromBlocks 1 B 0 1 * Matrix.fromBlocks Ai 0 0 Di = Matrix.fromBlocks 1 (A * B * Di) 0 1) := by sorry

end OMA.S_mo_435249
