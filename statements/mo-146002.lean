import Mathlib

/-!
# The symmetric polynomials form a subalgebra

Source: https://mathoverflow.net/questions/146002
Credit: @vince-gonzalez

The post looks for polynomials in `z₁, …, z_k` depending on two parameters `q` and `t`, orthogonal
under a cyclic product measure, reducing to `A₁` Macdonald polynomials when `k = 1`, and asks
whether such a family appears in the literature.

Formalized here is the ambient object any such family lives in: the symmetric multivariate
polynomials over a commutative semiring form a subalgebra, and membership in it is exactly
invariance under every permutation of the variables. Macdonald polynomials and the generalization
the post is after are bases of this subalgebra, which is what makes orthogonality with respect to a
measure on it a well-posed question.

NOT captured: the parameters `q` and `t`, the cyclic product measure, orthogonality, the
specialization to `A₁` Macdonald polynomials, the difference operators the family should
diagonalize, and whether such a family is in the literature.
-/

namespace OMA.S_mo_146002

theorem main : ∀ (σ R : Type) [CommSemiring R] (p : MvPolynomial σ R),
    p ∈ MvPolynomial.symmetricSubalgebra σ R ↔ p.IsSymmetric := by
  sorry

end OMA.S_mo_146002
