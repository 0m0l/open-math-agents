import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
Normality question. Use the normalization definition of the compactified
level stack, over the base with n inverted. On an affine trivializing atlas
of the base stack take the integral closures in the function fields of
the components of the level cover. For Γ₁(n) the generic level structure
is a primitive n-torsion point. The actual equations of its field extension
are irrelevant here.

We prove the result for ANY such normalization presentation of an
irreducible stack. Use a finite nonempty family of integral charts, and
for each pair use all pieces of an integral affine cover of their overlap.
Both overlap projections are dominant (nonempty open images on integral
charts). Write u for the unit changing the chosen frames of the Hodge
line. A polynomial on each chart records a finite sum over nonnegative
weights. The overlap equation below at degree k changes the coefficient
by u^k, precisely the descent condition for a section of the k-th power.
This includes overlaps of a chart with itself and does not require a fine
moduli scheme. No freeness of a group action or division by its order.

This is the section-ring calculation in atlas coordinates, not a construction
of the moduli stack or a classification of regular levels.
-/

namespace OMA.S_mo_248771

open Polynomial
noncomputable section

def trans {R B : Type} [CommRing R] [CommRing B] (f : R →+* B) (u : Bˣ) :
    R[X] →+* B[X] :=
  (compRingHom (C (u : B) * X)).comp (mapRingHom f)

def sectionRing {I : Type} {R : I → Type} [∀ i, CommRing (R i)]
    {J : I → I → Type} {B : (i j : I) → J i j → Type}
    [∀ i j e, CommRing (B i j e)]
    (s : ∀ i j e, R i →+* B i j e) (t : ∀ i j e, R j →+* B i j e)
    (u : ∀ i j e, (B i j e)ˣ) : Subring (∀ i, (R i)[X]) where
  carrier := {p | ∀ i j e, trans (s i j e) (u i j e) (p i) = mapRingHom (t i j e) (p j)}
  zero_mem' := by intro i j e; simp
  one_mem' := by intro i j e; simp
  add_mem' := by intro x y hx hy i j e; simp only [Pi.add_apply,map_add,hx i j e,hy i j e]
  neg_mem' := by intro x hx i j e; simp only [Pi.neg_apply,map_neg,hx i j e]
  mul_mem' := by intro x y hx hy i j e; simp only [Pi.mul_apply,map_mul,hx i j e,hy i j e]

theorem main :
    ∀ (I : Type) [Finite I] [Nonempty I]
      (A K : I → Type) [∀ i, CommRing (A i)] [∀ i, Field (K i)] [∀ i, Algebra (A i) (K i)]
      (J : I → I → Type) [∀ i j, Nonempty (J i j)]
      (B : (i j : I) → J i j → Type) [∀ i j e, CommRing (B i j e)] [∀ i j e, IsDomain (B i j e)]
      (s : ∀ i j e, integralClosure (A i) (K i) →+* B i j e)
      (t : ∀ i j e, integralClosure (A j) (K j) →+* B i j e)
      (u : ∀ i j e, (B i j e)ˣ),
      (∀ i j e, Function.Injective (s i j e)) →
      (∀ i j e, Function.Injective (t i j e)) →
      IsDomain (sectionRing s t u) ∧ IsIntegrallyClosed (sectionRing s t u) := by
  sorry

end
end OMA.S_mo_248771
