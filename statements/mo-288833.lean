import Mathlib

/-!
# Points of a scheme and Galois orbits of points of its base change
Source: https://mathoverflow.net/questions/288833

For a scheme X of finite type over a field k, with Xbar the base change to an algebraic closure
kbar of k, the asker recalls that closed points of X correspond to orbits of Gal = Aut(kbar/k) on
the closed points of Xbar, and asks whether the same holds for non-closed points (and then for
arbitrary closed subsets).

The claim below is the affine statement for arbitrary points (prime ideals), and with no finiteness
hypothesis: let k be a field, A a commutative k-algebra, K an algebraic closure of k and
B = A tensor_k K, so that Spec B is the base change of Spec A. Then every prime ideal of A is the
contraction of a prime ideal of B, and two prime ideals of B have the same contraction to A if and
only if they are conjugate under Aut(K/k), acting on B through the second tensor factor. So the map
Spec B to Spec A identifies Spec A with the quotient of Spec B by Aut(K/k), for all points and not
only for closed ones. Since schemes are glued from affine pieces this describes the points of any
k-scheme in the affine charts. This also holds for imperfect k, where Aut(K/k) is not a Galois
group of a separable closure.
-/

namespace OMA.S_mo_288833

theorem main : ∀ (k : Type) [Field k] (A : Type) [CommRing A] [Algebra k A],
    (∀ p : Ideal A, p.IsPrime →
      ∃ P : Ideal (TensorProduct k A (AlgebraicClosure k)), P.IsPrime ∧
        P.comap (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := A)
          (B := AlgebraicClosure k)) = p) ∧
    (∀ P Q : Ideal (TensorProduct k A (AlgebraicClosure k)), P.IsPrime → Q.IsPrime →
      (P.comap (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := A)
          (B := AlgebraicClosure k)) =
        Q.comap (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := A)
          (B := AlgebraicClosure k)) ↔
      ∃ σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k,
        Q = P.comap (Algebra.TensorProduct.map (AlgHom.id k A) σ.toAlgHom))) := by
  sorry

end OMA.S_mo_288833
