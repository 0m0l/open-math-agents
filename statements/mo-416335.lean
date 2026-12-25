import Mathlib

/-!
# Symmetric Group Embedding `S_n ↪ GL_n(K)` and Artin's Fixed-Field Degree Theorem

Source: https://mathoverflow.net/questions/416335 (question body on geometric
approaches to the inverse Galois problem, and comment citing Emmy Noether's
rationality approach via fixed fields of finite group actions).

This statement formalizes two exact Galois-theoretic pillars:
1. **Artin's fixed-field theorem (`[L : L^G] = |G|` and `Gal(L / L^G) ≃* G`):**
   for any field `L`, any finite group `G`, and any faithful action
   `[MulSemiringAction G L] [FaithfulSMul G L]`, the fixed field
   `FixedPoints.subfield G L` satisfies
   `Module.finrank (FixedPoints.subfield G L) L = Nat.card G` and
   `Nonempty ((L ≃ₐ[FixedPoints.subfield G L] L) ≃* G)`.
2. **Faithful permutation representation `S_n ↪ GL_n(K)`:**
   for any commutative ring `R` and any `n : ℕ`, the permutation matrix map
   `σ ↦ Equiv.Perm.permMatrix R σ` is an injective anti-homomorphism
   `(σ * τ).permMatrix R = τ.permMatrix R * σ.permMatrix R`
   (when `Nontrivial R`; equivalently `Equiv.Perm.permMatrixHom`, mapping
   `σ ↦ σ⁻¹.permMatrix R`, is a monoid homomorphism) with
   `(σ.permMatrix R).det = Equiv.Perm.sign σ`.

What is not formalized: Noether's problem counterexamples (Swan, Saltman,
Bogomolov) or the inverse Galois problem over `ℚ`.

Credit: @yhay81
-/

namespace OMA.S_mo_416335

theorem main : (∀ (G L : Type) [Group G] [Finite G] [Field L] [MulSemiringAction G L] [FaithfulSMul G L], Module.finrank (FixedPoints.subfield G L) L = Nat.card G ∧ Nonempty ((L ≃ₐ[FixedPoints.subfield G L] L) ≃* G)) ∧ (∀ (R : Type) [CommRing R] [Nontrivial R] (n : ℕ) (σ τ : Equiv.Perm (Fin n)), (σ * τ).permMatrix R = τ.permMatrix R * σ.permMatrix R ∧ (σ.permMatrix R).det = (Equiv.Perm.sign σ : R) ∧ (σ.permMatrix R = τ.permMatrix R → σ = τ)) := by sorry

end OMA.S_mo_416335
