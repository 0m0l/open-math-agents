import Mathlib

/-!
# Moduli space of modules with fixed length

Source: https://mathoverflow.net/questions/38130
Credit: @samuelkahessay

The source asks for an approach to Lₙ(R) beyond the coefficient-field
case, with particular interest in geometry and a GL-orbit description.
Here is such a description by submodules in a fixed free module. It
works in particular for all Artinian local rings with algebraically
closed residue field, with no coefficient field required. In fact the
construction works over any commutative ring.

Take colength n submodules P of E = Rⁿ. Send P to P × E in E × E and
use the orbits of GL(E × E) meeting this locus. These orbits classify
length n modules. Moreover, every specified quotient isomorphism lifts
to an orbit witness of the displayed two-matrix form, without having to
choose invertible lifts on E. This describes the set of classes asked
for, not a claim that a coarse moduli scheme represents a functor.
-/

namespace OMA.S_mo_38130

universe u v

abbrev Space (R : Type u) (n : ℕ) := Fin n → R

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The stabilization of a relation submodule by a free summand. -/
def stable (P : Submodule R (Space R n)) : Submodule R (Space R n × Space R n) :=
  P.prod ⊤

/-- Restriction of the ambient general linear orbit relation. -/
def SameOrbit (P Q : Submodule R (Space R n)) : Prop :=
  ∃ g : (Space R n × Space R n) ≃ₗ[R] (Space R n × Space R n),
    (stable P).map g.toLinearMap = stable Q

theorem main : ∀ (R : Type u) [CommRing R] (n : ℕ),
    (∀ (M : Type v) [AddCommGroup M] [Module R M],
      Module.length R M = n ↔
      ∃ P : Submodule R (Space R n), Module.length R (Space R n ⧸ P) = n ∧
        Nonempty ((Space R n ⧸ P) ≃ₗ[R] M)) ∧
    (∀ P Q : Submodule R (Space R n),
      Nonempty ((Space R n ⧸ P) ≃ₗ[R] (Space R n ⧸ Q)) ↔ SameOrbit P Q) ∧
    (∀ (P Q : Submodule R (Space R n)) (e : (Space R n ⧸ P) ≃ₗ[R] (Space R n ⧸ Q)),
      ∃ (A B : Space R n →ₗ[R] Space R n)
        (g : (Space R n × Space R n) ≃ₗ[R] (Space R n × Space R n)),
        (stable P).map g.toLinearMap = stable Q ∧
        ∀ x y, g (x,y) = (A (x - B y) + y, x - B y) ∧
          Q.mkQ (g (x,y)).1 = e (P.mkQ x)) := by
  sorry

end OMA.S_mo_38130
