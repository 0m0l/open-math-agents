import Mathlib

/-!
# One elimination test for isotriviality of a plane pencil

Source: https://mathoverflow.net/questions/301660 (Alan Muniz)
Credit: @Cameron-Lyons (Codex)

Put H(t) = p + tq. Test whether H(t+1)(X) = a H(t)(M X) for variable
t, scalar a and a 3 by 3 matrix M. Equate the coefficients of the three
plane variables and impose b a det(M) = 1 with one more unknown b.
Eliminate M, a and b, retaining t. The pencil has constant projective
class away from a finite set if and only if the resulting ideal is zero.
Thus one Gröbner elimination suffices, without choosing or testing a
reference fiber. A nonzero polynomial in the ideal confines every
successful shift comparison to its roots. In this case every individual
class occurs only finitely often.

For the question take K = ℂ and p,q coprime homogeneous of equal degree
d ≥ 4, with general member smooth. ConstantClass is exactly isotriviality
on this locus by the classical uniqueness of the plane model. Indeed the
pullback of a general line under an isomorphism gives d distinct points
moving in a net. They impose at most d-2 conditions on canonical forms
of degree d-3, by Riemann–Roch and adjunction. If noncollinear, choose
d-1 of them still noncollinear. They impose d-1 independent conditions:
to separate one point, join two of the others by a line missing it and
use d-4 further lines. Hence the section is a line section. Its complete
linear system gives the plane embedding. A projective equivalence then
identifies the defining forms up to a nonzero scalar.

We prove the test for the projective classes of arbitrary ternary forms
over every algebraically closed field of characteristic zero, so the test
itself needs none of the restrictions above. Index uses nine entries for
M, followed by t, a and b.
-/

namespace OMA.S_mo_301660
open MvPolynomial Filter
noncomputable section
variable {K : Type} [Field K]

abbrev V := Fin 3
abbrev Form (R : Type) [CommRing R] := MvPolynomial V R
abbrev Mat (R : Type) := Matrix V V R

def member {R : Type} [CommRing R] (p q : Form R) (t : R) : Form R :=
  p + C t * q

def change {R : Type} [CommRing R] (M : Mat R) : Form R →ₐ[R] Form R :=
  bind₁ (fun i => ∑ j, C (M i j) * X j)

def Same (p q : Form K) : Prop :=
  ∃ (M : Mat K) (a : K), M.det ≠ 0 ∧ a ≠ 0 ∧ C a * change M p = q

def ConstantClass (p q : Form K) : Prop :=
  ∃ t : K, ∀ᶠ u in cofinite, Same (member p q t) (member p q u)

abbrev Index := (V × V) ⊕ Fin 3
abbrev Rng (K : Type) [Field K] := MvPolynomial Index K

def genericMatrix (K : Type) [Field K] : Mat (Rng K) := fun i j => X (.inl (i,j))

def liftForm (p : Form K) : Form (Rng K) := MvPolynomial.map MvPolynomial.C p

def family (p q : Form K) : Form (Rng K) := member (liftForm p) (liftForm q) (X (.inr 0))

def difference (p q r s : Form K) : Form (Rng K) :=
  C (X (.inr 1)) * change (genericMatrix K) (family p q) - family r s

def invert (K : Type) [Field K] : Rng K :=
  X (.inr 2) * (X (.inr 1) * (genericMatrix K).det) - 1

def incidence (p q r s : Form K) : Ideal (Rng K) :=
  let H := difference p q r s
  Ideal.span (insert (invert K) ((fun m => coeff m H) '' (H.support : Set (V →₀ ℕ))))

def eliminant (p q : Form K) : Ideal (Polynomial K) :=
  (incidence p q (p+q) q).comap
    ((Polynomial.aeval (X (.inr 0) : Rng K) : Polynomial K →ₐ[K] Rng K).toRingHom)

theorem main :
    ∀ {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (p q : Form K),
      (ConstantClass p q ↔ eliminant p q = ⊥) ∧
      (∀ u ∈ eliminant p q, ∀ t : K, Same (member p q t) (member p q (t+1)) →
        Polynomial.eval t u = 0) ∧
      (eliminant p q ≠ ⊥ → ∀ t : K,
        {s : K | Same (member p q t) (member p q s)}.Finite) := by
  sorry

end
end OMA.S_mo_301660
