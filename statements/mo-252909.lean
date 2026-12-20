import Mathlib

/-!
# Trace and determinant: the identities the generalization rests on

Source: https://mathoverflow.net/questions/252909
Credit: @vince-gonzalez

The post discusses the standard relation between trace and determinant, which log and exp let one
pass between, and asks about generalizing it to Fredholm kernels, where the kernel of an integral
operator plays the role of a matrix and integration the role of matrix multiplication.

Formalized here are the finite-dimensional identities the post takes as its starting point, over the
complex numbers: the trace is invariant under cyclic permutation of a product, the determinant is
multiplicative, and on a diagonal matrix the trace is the sum and the determinant the product of the
diagonal entries, which is the eigenvector representation the post says makes the relation easiest
to understand.

NOT captured: the Fredholm setting itself, the associated zeta functions, and the log/exp passage
between the additive and multiplicative pictures, which is what the post is actually asking to
generalize.
-/

namespace OMA.S_mo_252909

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ),
    (A * B).trace = (B * A).trace ∧ (A * B).det = A.det * B.det ∧
      (∀ d : Fin n → ℂ, (Matrix.diagonal d).trace = ∑ i, d i ∧
        (Matrix.diagonal d).det = ∏ i, d i) := by
  sorry

end OMA.S_mo_252909
