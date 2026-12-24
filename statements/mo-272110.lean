import Mathlib

/-!
# Cartan decomposition for GL_n(C[z, z^{-1}]) with respect to GL_n(C[z])
Source: https://mathoverflow.net/questions/272110
The asker knows the Cartan decomposition G((z)) = disjoint union of G[[z]] z^lambda G[[z]] and asks
whether G[z, z^{-1}] = union of G[z] z^lambda G[z] over dominant coweights lambda.
Claim formalized here, for G = GL_n over the complex numbers: every invertible matrix M over the
Laurent polynomial ring C[z, z^{-1}] factors as A * diag(z^(lam 1), ..., z^(lam n)) * B with
A, B invertible over the polynomial ring C[z] and lam a dominant cocharacter, i.e.
lam 1 >= lam 2 >= ... >= lam n. (Disjointness of the union already follows from the known
decomposition over C((z)), since C[z] is contained in C[[z]].)
-/

namespace OMA.S_mo_272110

open Polynomial LaurentPolynomial

theorem main : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ[T;T⁻¹]), IsUnit M →
    ∃ (lam : Fin n → ℤ) (A B : Matrix (Fin n) (Fin n) ℂ[X]),
      Antitone lam ∧ IsUnit A ∧ IsUnit B ∧
      M = A.map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) *
        Matrix.diagonal (fun i => (T (lam i) : ℂ[T;T⁻¹])) *
        B.map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) := by
  sorry

end OMA.S_mo_272110
