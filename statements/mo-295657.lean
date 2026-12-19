import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
Take an algebraically closed field of characteristic two. Let X be the
complete rational nodal curve obtained by identifying zero and infinity
on the projective line. Take the reduced base Y = Spec k[t,t⁻¹]. On
the normalization use the trivial line, identifying the fibers at zero
and infinity by the unit t².

The following are the gluing equations after arbitrary affine base change.
A frame on each of the two affine charts is a polynomial unit. They
must agree on the Laurent overlap and satisfy the fiber identification
at the node. We prove the universal closed-locus condition on all
quotients, and exhibit a nonzero square-zero element in its coordinate
ring. The example works over any field of characteristic two.
-/
namespace OMA.S_mo_295657
open LaurentPolynomial

def HasFrame {B : Type} [CommRing B] (u : B) : Prop :=
  ∃ f g : Polynomial B, IsUnit f ∧ IsUnit g ∧
    Polynomial.toLaurent f = invert (Polynomial.toLaurent g) ∧
    f.coeff 0 = u ^ 2 * g.coeff 0

theorem main :
    (∀ (B : Type) [CommRing B] (u : B), HasFrame u ↔ u ^ 2 = 1) ∧
    ∀ (K : Type) [Field K], (1:K) + 1 = 0 →
      let A := LaurentPolynomial K
      let t : A := T 1
      let I : Ideal A := Ideal.span {(t - 1)^2}
      IsDomain A ∧ IsUnit t ∧
      (∀ J : Ideal A, HasFrame (Ideal.Quotient.mk J t) ↔ I ≤ J) ∧
      Ideal.Quotient.mk I (t - 1) ≠ 0 ∧ (Ideal.Quotient.mk I (t - 1))^2 = 0 := by
  sorry
end OMA.S_mo_295657
