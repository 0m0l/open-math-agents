import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace OMA.S_mo_384481

/-!
# MathOverflow 384481. The Euler extension survives all finite covers of the projective line.

Take the line bundle O(-2) on the projective line over a field k. Use the two
standard affine charts t and u = 1/t. In the ordinary two-chart Čech description
of H¹(O(-2)), multiply representatives by t. The resulting quotient is
k[t,t⁻¹] modulo t k[t] + u k[u]. The Euler class is represented by 1.

Here is the matrix version of that same Čech calculation. For a finite cover
of integral curves the direct image of the structure sheaf is free on each
chart (finite torsion-free modules over the PIDs k[t] and k[u]). Its positive
rank is n. With bases chosen, write U for the invertible change of frame on
the overlap, from the u-frame to the t-frame. In the endomorphism bundle
twisted by O(-2), a normalized coboundary is
    t A(t) + U u B(u) U⁻¹.
We write the equation after right multiplication by U, so the identity
cocycle becomes U. This works for EVERY vector bundle of positive rank
on the line, with no restriction on the transition matrix.

Indeed, if 1 were a coboundary on the cover, 1 = t a + u b with a,b regular
on the inverse images of the two charts. Multiplication by a and b on the
finite algebras gives precisely the two polynomial matrices A and B below.
The argument even excludes arbitrary endomorphisms, not just multiplications.
Thus the class cannot vanish on the cover. This is also the obstruction
to splitting the pulled-back sequence 0 → O(-2) → O(-1)² → O → 0.
For a tower, restrict to a dominating component and normalize. Blow-ups at
proper smooth centers on a smooth curve are isomorphisms, and a nonconstant
map of proper integral curves is finite. A splitting would pull back along
this restriction as well.
-/

open Polynomial

/-- Restriction from the chart at infinity, in the coordinate u = t⁻¹. -/
noncomputable def atInfinity (k : Type) [Field k] : Polynomial k →+* LaurentPolynomial k :=
  LaurentPolynomial.invert.toRingEquiv.toRingHom.comp Polynomial.toLaurent

/-- Normalized Čech differential in mixed frames, with the sign of the
second local section absorbed into B. -/
noncomputable def eulerBoundary {k : Type} [Field k] {n : ℕ}
    (U : Matrix (Fin n) (Fin n) (LaurentPolynomial k))
    (A B : Matrix (Fin n) (Fin n) (Polynomial k)) :=
  Polynomial.toLaurent.mapMatrix ((X : Polynomial k) • A) * U +
    U * (atInfinity k).mapMatrix ((X : Polynomial k) • B)

/-- Two affine charts of a finite cover in local frames. A and B are
the coordinate rings over the t and u charts, R is the ring on their
overlap. The regular representations record multiplication in the local
free bases. The last two identities are the usual change of basis rules.
The result only needs these rules and therefore allows more general
representations as well. -/
structure CoverCharts (k : Type) [Field k] (n : ℕ)
    (A B R : Type) [CommRing A] [CommRing B] [CommRing R] where
  t : A
  u : B
  left : A →+* R
  right : B →+* R
  inverseCoord : left t * right u = 1
  mA : A →+* Matrix (Fin n) (Fin n) (Polynomial k)
  mB : B →+* Matrix (Fin n) (Fin n) (Polynomial k)
  mR : R →+* Matrix (Fin n) (Fin n) (LaurentPolynomial k)
  coordA : mA t = (X : Polynomial k) • 1
  coordB : mB u = (X : Polynomial k) • 1
  U : Matrix (Fin n) (Fin n) (LaurentPolynomial k)
  V : Matrix (Fin n) (Fin n) (LaurentPolynomial k)
  inv : U * V = 1
  glueLeft : ∀ a, mR (left a) = Polynomial.toLaurent.mapMatrix (mA a)
  glueRight : ∀ b, mR (right b) * U = U * (atInfinity k).mapMatrix (mB b)

/-- The normalized Euler cocycle 1 does not lie in the Čech coboundaries
t A + u B on the cover. -/
theorem main :
    ∀ (k : Type) [Field k] (n : ℕ) [Nonempty (Fin n)]
      (A B R : Type) [CommRing A] [CommRing B] [CommRing R]
      (C : CoverCharts k n A B R),
      ¬ ∃ (a : A) (b : B), C.left (C.t * a) + C.right (C.u * b) = 1 := by
  sorry

end OMA.S_mo_384481
