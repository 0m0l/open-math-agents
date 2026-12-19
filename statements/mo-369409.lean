import Mathlib

/-!
# Riemannian K-theory is ordinary K-theory: algebraic equivalence of projections is
# Murray-von Neumann equivalence in any unital C*-algebra
Source: https://mathoverflow.net/questions/369409

The asker equips vector bundles over a compact Hausdorff space X with continuous fibrewise inner
products and replaces isomorphism of bundles by isometric isomorphism in the three relations
defining K-theory. They ask whether this gives a new kind of K-theory, and whether the
construction extends from commutative unital C*-algebras C(X) to noncommutative unital
C*-algebras.

Answer: no new theory arises. Isomorphic Riemannian bundles are always isometrically isomorphic,
so each of the three metric relations coincides with the usual one and the resulting group is the
usual K-group. In operator-algebraic form (which is also the requested noncommutative version):
by Swan's theorem a Riemannian (Hermitian) bundle over X is the range of a self-adjoint
idempotent p in the C*-algebra M_n(C(X)), with the induced metric; a bundle isomorphism between
the ranges of p and q is a pair x, y with x * y = q and y * x = p (algebraic equivalence), and an
isometric isomorphism is an element v with star v * v = p and v * star v = q
(Murray-von Neumann equivalence). The theorem below shows that the two relations coincide for
projections in an arbitrary unital C*-algebra A (the classical polar decomposition argument,
see Rordam-Larsen-Laustsen, An Introduction to K-Theory for C*-Algebras, Ch. 2-3). Taking
A = M_n(C(X)) gives the commutative statement about Riemannian bundles; for general A it says
that the metric version of K_0 is the usual K_0(A).
-/

namespace OMA.S_mo_369409

theorem main : ∀ (A : Type) [CStarAlgebra A] (p q : A), IsStarProjection p → IsStarProjection q →
    ((∃ x y : A, x * y = q ∧ y * x = p) ↔ ∃ v : A, star v * v = p ∧ v * star v = q) := by
  sorry

end OMA.S_mo_369409
