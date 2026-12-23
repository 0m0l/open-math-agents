import Mathlib.Algebra.Ring.Basic

/-!
MO 184826. A jumping-rank equivalence relation whose fppf quotient
is not an algebraic space. Take X = A² with coordinates (x,y).
Identify (x,y) and (x,y') if x(y-y')=0. This is a closed equivalence
relation, diagonal over x≠0 and a trivial affine line bundle over x=0.
Its image coordinates are (x,z)=(x,xy): on affines the quotient is
{(x,z) | x divides z}. This is already a sheaf, since membership in
(x) is faithfully flat local (apply faithful flatness to z mod x).

For an algebraic space, two dual-number points at the same rational
point over an algebraically closed field lift jointly to the square-zero
plane: choose a common point in an étale chart, lift uniquely and use
the affine neighborhood of the chosen point. Below the two points
(ε,0) and (ε,ε) have no such common lift. We compute with the actual
square-zero multiplication on k ⊕ k². Thus the stated hypotheses do
not even guarantee an ordinary algebraic space quotient.
-/

namespace OMA.S_mo_184826

variable {k : Type} [CommRing k]

def rel (p q : k × k) : Prop := p.1 = q.1 ∧ p.1 * (p.2-q.2) = 0

def invariants (p : k × k) := (p.1, p.1 * p.2)

def mul2 (x y : k × k) : k × k :=
  (x.1*y.1, x.1*y.2 + x.2*y.1)

def mul3 (x y : k × k × k) : k × k × k :=
  (x.1*y.1, x.1*y.2.1 + x.2.1*y.1, x.1*y.2.2 + x.2.2*y.1)

def first (x : k × k × k) : k × k := (x.1,x.2.1)
def second (x : k × k × k) : k × k := (x.1,x.2.2)

theorem main :
    (∀ (R : Type) [CommRing R] (p q : R × R), rel p q ↔ invariants p = invariants q) ∧
    (∀ (R : Type) [CommRing R] (x z : R),
      (∃ p, invariants p = (x,z)) ↔ (∃ y, z = x*y)) ∧
    (∀ (k : Type) [CommRing k] [Nontrivial k],
      let ε : k × k := (0,1)
      mul2 ε (0,0) = (0,0) ∧ mul2 ε (1,0) = ε ∧
      ¬ ∃ x y : k × k × k, first x = ε ∧ second x = ε ∧
        first (mul3 x y) = (0,0) ∧ second (mul3 x y) = ε) := by
  sorry

end OMA.S_mo_184826
