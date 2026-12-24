import Mathlib

/-!
# Chern-Weil Invariant Polynomials `ℂ[𝔤]^G`: Adjoint Invariance, Traces, Charpoly, and Newton Identities

Source: https://mathoverflow.net/q/260026 (question body defining the
adjoint-invariant polynomial algebra `ℂ[𝔤]^G = {f ∈ ℂ[𝔤] | f(Ad_g x) = f(x)}`
for the Chern-Weil homomorphism `ℂ[𝔤]^G → H^*_dR(M, ℂ)`, `f ↦ f(F_∇)`).

This statement formalizes four exact algebraic pillars of the invariant
polynomial algebra `R[M_n(R)]^{GL_n(R)}` (Chern-Weil theory):

1. Subalgebra structure of `invPolys R n := {f : Matrix (Fin n) (Fin n) R → R |
   ∀ g : GL_n(R), ∀ X, f (g X g⁻¹) = f X}`:
   closed under `0, 1, +, *, -`, and scalar multiplication (forming a genuine
   `Subalgebra R (Matrix (Fin n) (Fin n) R → R)`!), and every evaluation at a
   curvature 2-form commutes with gauge transformations `F ↦ g F g⁻¹`.
2. Fundamental Chern-Weil generators lie in `invPolys R n`:
   - every trace power sum `p_k(X) = trace(X^k)` is `GL_n`-adjoint-invariant
     (yielding the **Chern character** `ch(F) = tr(exp(iF/(2π)))`!),
   - the determinant `det(X)` is `GL_n`-adjoint-invariant (yielding the Euler /
     top Chern class `c_n`!),
   - every characteristic-polynomial coefficient `c_k(X) = coeff k X.charpoly`
     is `GL_n`-adjoint-invariant (yielding all **Chern classes** `c_1, ..., c_n`!).
3. Exact `GL_2` Newton / Chern-character relations between elementary
   symmetric invariants `c_1 = tr(X), c_2 = det(X)` and power sums
   `p_k = tr(X^k)`:
   - `p_1(X) = c_1(X)`,
   - `p_2(X) = c_1(X)^2 - 2 * c_2(X)` (giving `ch_2 = (c_1^2 - 2 c_2) / 2`!),
   - `p_3(X) = c_1(X)^3 - 3 * c_1(X) * c_2(X)` (Cayley-Hamilton `X^2 - c_1 X + c_2 I = 0`!).
4. Exact abelianization / vanishing for `SO(2)` (or `O(2)`): for `2×2`
   skew-symmetric matrices `X(t) = [[0, -t], [t, 0]]`, `p_1 = 0`, `p_3 = 0`,
   `det(X(t)) = t^2` (square of the **Pfaffian / Euler class** `Pf(X(t)) = t`!),
   and `p_2(X(t)) = -2 * t^2` (showing all odd Chern-Weil invariants vanish on
   `𝔰𝔬(2)`, leaving `ℂ[t^2]`).

What is not formalized: the de Rham complex of the simplicial stack `B_∇ G`
(Freed-Hopkins Theorem 7.20) or the isomorphism `ℂ[𝔤]^G ≅ H^*_dR(BG, ℂ)`.

Credit: @yhay81
-/

namespace OMA.S_mo_260026

/-- The `R`-subalgebra of `GL_n(R)`-adjoint-invariant functions on `M_n(R)`. -/
def invSubalg (R : Type) [CommRing R] (n : ℕ) : Subalgebra R (Matrix (Fin n) (Fin n) R → R) where
  carrier := {f | ∀ (g : Matrix.GeneralLinearGroup (Fin n) R) (X : Matrix (Fin n) (Fin n) R),
    f (g.1 * X * g⁻¹.1) = f X}
  mul_mem' {f₁ f₂} h₁ h₂ g X := by change f₁ _ * f₂ _ = f₁ X * f₂ X; rw [h₁ g X, h₂ g X]
  one_mem' _ _ := rfl
  add_mem' {f₁ f₂} h₁ h₂ g X := by change f₁ _ + f₂ _ = f₁ X + f₂ X; rw [h₁ g X, h₂ g X]
  zero_mem' _ _ := rfl
  algebraMap_mem' _ _ _ := rfl

/-- `2×2` skew-symmetric matrix `[[0, -t], [t, 0]] ∈ 𝔰𝔬(2)`. -/
def skew2 {R : Type} [CommRing R] (t : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, -t; t, 0]

theorem main :
    (∀ (R : Type) [CommRing R] (n : ℕ),
      (∀ k : ℕ, (fun X : Matrix (Fin n) (Fin n) R ↦ (X ^ k).trace) ∈ invSubalg R n) ∧
      ((fun X : Matrix (Fin n) (Fin n) R ↦ X.det) ∈ invSubalg R n) ∧
      (∀ k : ℕ, (fun X : Matrix (Fin n) (Fin n) R ↦ X.charpoly.coeff k) ∈ invSubalg R n)) ∧
    (∀ (R : Type) [CommRing R] (X : Matrix (Fin 2) (Fin 2) R),
      (X ^ 1).trace = X.trace ∧
      (X ^ 2).trace = X.trace ^ 2 - 2 * X.det ∧
      (X ^ 3).trace = X.trace ^ 3 - 3 * X.trace * X.det) ∧
    (∀ (R : Type) [CommRing R] (t : R),
      (skew2 t).trace = 0 ∧
      (skew2 t).det = t ^ 2 ∧
      ((skew2 t) ^ 2).trace = -2 * t ^ 2 ∧
      ((skew2 t) ^ 3).trace = 0) := by
  sorry

end OMA.S_mo_260026
