import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
Question (1) has a negative answer already in the relative tangent term.
Fix the smooth three-pointed projective line (marks 0, 1, ∞), take degree
zero and the affine chart of the target projective line around zero.
Maps with image in this chart form a neighborhood of the constant zero
map. The source is already stable. There is no change of source in
this relative term.

Over any affine test ring B, give such a map by a polynomial in each
of the two source coordinates, equal on the Laurent overlap. We show
these families are exactly constants with value in B. Thus this chart
of the fixed-source map space is the affine line, with variable X.
The lifts of the zero map to dual numbers identify the actual space
of first order deformations with K.

On this smooth chart the relative Ext^0 sheaf is the dual of the
differentials. Since the differential module is free of rank one,
its dual localized at zero is Hom over K[X] from that module to the
local ring. We show that not even an injective K-linear map exists
from that stalk to the space of first order deformations. The issue
is stalk versus fiber, not exactness of taking stalks.
-/
namespace OMA.S_mo_108722

open Polynomial KaehlerDifferential

def Compatible {B : Type} [CommRing B] (f g : B[X]) : Prop :=
  f.toLaurent = LaurentPolynomial.invert g.toLaurent

theorem main :
    (∀ (B : Type) [CommRing B] (f g : B[X]),
      Compatible f g ↔ ∃! b : B, f = C b ∧ g = C b) ∧
    ∀ (K : Type) [Field K],
      (∀ f g : (DualNumber K)[X],
        (Compatible f g ∧ f.map (TrivSqZeroExt.fstHom K K K).toRingHom = 0 ∧
          g.map (TrivSqZeroExt.fstHom K K K).toRingHom = 0) ↔
        ∃! v : K, f = C (TrivSqZeroExt.inr v) ∧ g = C (TrivSqZeroExt.inr v)) ∧
      let p := RingHom.ker (evalRingHom (0 : K))
      letI : p.IsPrime := RingHom.ker_isPrime _
      let R := Localization.AtPrime p
      (∃ e : Ω[K[X]⁄K] ≃ₗ[K[X]] K[X], e (D K K[X] X) = 1) ∧
      (∀ F : (Ω[K[X]⁄K] →ₗ[K[X]] R) → K,
        (∀ (a : K) d, F (C a • d) = a * F d) → ¬ Function.Injective F) := by
  sorry

end OMA.S_mo_108722
