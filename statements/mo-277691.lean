import Mathlib

/-!
# Polarized vs unpolarized automorphisms of E x E and finiteness of O(H, Z) (MO 277691)

Source: https://mathoverflow.net/questions/277691
Specifically, the comments on the question:
- Comment [5]: Aut(JC) (polarized) is always finite, whereas unpolarized Aut(E x E) contains
  GL(2, Z) and can therefore be infinite.
- Comments [3] and [0]: the sign-diagonal matrices diag(±1, ±1) preserve the product
  polarization on E x E (since -1 preserves the polarization of E), and whether an automorphism
  respects a polarization depends on the chosen polarization.

Formalized here (all self-contained via integral Gram matrices H in M_n(Z)):
1. GL(2, Z) is infinite (explicit unipotent family n |-> [[1, n], [0, 1]]).
2. For every n : Nat and every symmetric positive-definite matrix H : Matrix (Fin n) (Fin n) Z
   (i.e. H^T = H and sum_{i,j} v_i H_{ij} v_j > 0 for all nonzero v : Fin n -> R), the
   stabilizer {A : GL(n, Z) // A^T * H * A = H} is finite.
3. For the product polarization H = 1 on Z^2, the stabilizer has cardinality exactly 8, and
   every sign-diagonal matrix diag(e1, e2) with e1, e2 in {1, -1} preserves every diagonal
   polarization Matrix.diagonal ![d1, d2]. Moreover, -1 in GL(n, Z) preserves every matrix H.
4. Compatibility depends on the polarization: diag(1, -1) preserves 1 = [[1, 0], [0, 1]] but
   does not preserve the symmetric positive-definite matrix H0 = [[2, 1], [1, 2]], while the
   unipotent matrix [[1, 1], [0, 1]] does not preserve 1.

Note: The scheme-theoretic group Aut(J(C)) of an arbitrary Jacobian and Sekiguchi's theorem
are not formalized here; only the matrix/polarization statements from the comments above are.

Credit: @yhay81
-/

namespace OMA.S_mo_277691

def IsPosDefInt {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  H.transpose = H ∧ ∀ v : Fin n → ℝ, v ≠ 0 → 0 < ∑ i : Fin n, ∑ j : Fin n, v i * (H i j : ℝ) * v j

theorem main : Infinite (Matrix.GeneralLinearGroup (Fin 2) ℤ) ∧ (∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℤ), IsPosDefInt H → Finite {A : Matrix.GeneralLinearGroup (Fin n) ℤ // A.val.transpose * H * A.val = H}) ∧ (Nat.card {A : Matrix.GeneralLinearGroup (Fin 2) ℤ // A.val.transpose * (1 : Matrix (Fin 2) (Fin 2) ℤ) * A.val = 1} = 8) ∧ (∀ (ε₁ ε₂ : ℤ), (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) → ∀ (d₁ d₂ : ℤ), let D : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![ε₁, ε₂]; D.transpose * Matrix.diagonal ![d₁, d₂] * D = Matrix.diagonal ![d₁, d₂]) ∧ (∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℤ), (-1 : Matrix (Fin n) (Fin n) ℤ).transpose * H * (-1 : Matrix (Fin n) (Fin n) ℤ) = H) ∧ (let S : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![1, -1]; let H₀ : Matrix (Fin 2) (Fin 2) ℤ := ![![2, 1], ![1, 2]]; let U : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 1], ![0, 1]]; IsPosDefInt H₀ ∧ S.transpose * 1 * S = 1 ∧ S.transpose * H₀ * S ≠ H₀ ∧ U.transpose * 1 * U ≠ 1) := by sorry

end OMA.S_mo_277691
