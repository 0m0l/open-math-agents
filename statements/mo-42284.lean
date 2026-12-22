import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.CharZero.Defs

/-!
Negative example for both automatic extension and induced action by
specialization. For a nontrivial totally ramified quadratic extension
of p-adic fields, take the smooth proper model ℙ¹ of the upper field.
R is its ring of integers, r is reduction, and σ the nontrivial Galois
element, acting trivially on the residue field. No choice of uniformizer
or tame hypothesis is needed. Work in homogeneous coordinates over R:
equalities up to a nonzero multiplier hold on the generic fiber.
T has determinant (2u)² and conjugates the usual semilinear action to F,
so the generic action is a genuine descent datum even for a split form.
Any induced special-fiber map would specialize all R-sections consistently.
Two sections reducing to [1:0] instead have images reducing to [1:0]
and [0:1]. This is an obstruction even to a set map compatible with
specialization, not a claim about extending the abstract group alone.
-/

namespace OMA.S_mo_42284
variable {R : Type} [CommRing R]

def F (σ : R ≃+* R) (u : R) (p : R × R) :=
  (u * σ p.1 + σ p.2, u * σ p.2)

def T (u : R) (p : R × R) := (2*u*p.1+p.2, 2*u*p.2)

def proportional (p q : R × R) : Prop := p.1*q.2 = p.2*q.1

def red {k : Type} [CommRing k] (r : R →+* k) (p : R × R) := (r p.1,r p.2)

theorem main : ∀ {R k : Type} [CommRing R] [IsDomain R] [CharZero R]
    [CommRing k] [Nontrivial k] (r : R →+* k) (σ : R ≃+* R),
    (∀ x, σ (σ x) = x) → (∀ x, r (σ x) = r x) → (∃ x, σ x ≠ x) →
    ∃ u : R, u ≠ 0 ∧ r u = 0 ∧ (2*u)^2 ≠ 0 ∧
      (∀ p, F σ u (F σ u p) = (-u^2*p.1, -u^2*p.2)) ∧
      (∀ p : R × R, let q := T u (σ p.1,σ p.2)
            F σ u (T u p) = (-u*q.1,-u*q.2)) ∧
      ∃ p q a b : R × R,
        red r p = (1,0) ∧ red r q = (1,0) ∧
        F σ u p ≠ 0 ∧ F σ u q ≠ 0 ∧
        proportional (F σ u p) a ∧ proportional (F σ u q) b ∧
        red r a = (1,0) ∧ red r b = (0,1) ∧
        ¬ proportional (red r a) (red r b) := by
  sorry
end OMA.S_mo_42284
