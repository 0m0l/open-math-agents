import Mathlib

/-!
# Mod p Hecke Polynomials, Distinctness Criterion, and Reducible 2D Representations

Source: https://mathoverflow.net/questions/91421 (question body recalling Gross's
1990 tameness criterion for mod `p` modular Galois representations `rho_f` with
`charpoly (rho_f(Frob_l)) = X^2 - a_l X + eps(l) l^{k-1}`, `2 <= k <= p`, `a_p != 0`,
and `a_p^2 != eps(p)` at `k = p`, plus comments on the reducible case).

This statement formalizes four exact algebraic cores:
1. For any field `F` and any `A : Matrix (Fin 2) (Fin 2) F`,
   `A.charpoly = X^2 - C A.trace * X + C A.det`.
2. Over `ZMod p` (prime `p`), for any weight `k ≥ 2`, `(p : ZMod p) ^ (k - 1) = 0`,
   so the mod `p` Hecke polynomial `X^2 - C a_p * X + C (eps * (p : ZMod p)^(k-1))`
   factors as `X * (X - C a_p)` and has distinct roots `0` and `a_p` iff `a_p ≠ 0`.
3. For any field `F`, `a_p ≠ 0`, and `eps : F`, the condition `a_p ^ 2 ≠ eps` is
   equivalent to `a_p ≠ eps * a_p⁻¹` (distinctness of the companion-form parameters
   `a_p` and `eps / a_p`).
4. For any reducible (upper-triangular) matrix `A = !![c₁, b; 0, c₂]` over a field `F`,
   `A.trace = c₁ + c₂`, `A.det = c₁ * c₂`, and `A.charpoly = (X - C c₁) * (X - C c₂)`.

What is not formalized: crystalline/Barsotti-Tate Galois deformation theory or
Gross's theorem on companion forms.

Credit: @yhay81
-/

namespace OMA.S_mo_91421

theorem main : (∀ (F : Type) [Field F] (A : Matrix (Fin 2) (Fin 2) F), A.charpoly = Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + Polynomial.C A.det) ∧ (∀ (p k : ℕ) [Fact p.Prime] (a_p eps : ZMod p), 2 ≤ k → (Polynomial.X ^ 2 - Polynomial.C a_p * Polynomial.X + Polynomial.C (eps * (p : ZMod p) ^ (k - 1)) = Polynomial.X * (Polynomial.X - Polynomial.C a_p)) ∧ ((0 : ZMod p) ≠ a_p ↔ a_p ≠ 0)) ∧ (∀ (F : Type) [Field F] (a_p eps : F), a_p ≠ 0 → (a_p ^ 2 ≠ eps ↔ a_p ≠ eps * a_p⁻¹)) ∧ (∀ (F : Type) [Field F] (c₁ c₂ b : F), let A : Matrix (Fin 2) (Fin 2) F := !![c₁, b; 0, c₂]; A.trace = c₁ + c₂ ∧ A.det = c₁ * c₂ ∧ A.charpoly = (Polynomial.X - Polynomial.C c₁) * (Polynomial.X - Polynomial.C c₂)) := by sorry

end OMA.S_mo_91421
