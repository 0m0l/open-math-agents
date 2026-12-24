import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
A counterexample to étaleness on the arbitrary affine open in
https://mathoverflow.net/questions/303921.

Take p = 2 and N = 5. Behrens and Ormsby, equations (1.1.8)–(1.1.9),
identify Y₁(5) over ℤ[1/5] with the affine b-line with discriminant
Δ = b^5(b^2 - 11b - 1) inverted. The universal pointed curve in these
coordinates is y^2 + (1 - b)xy - by = x^3 - bx^2 with point (0, 0).
Their proof of Corollary 1.1.11 computes the formal group doubling series
in its standard parameter as 2z + (b - 1)z^2 + O(z^3).
In characteristic 2, doubling factors as relative Frobenius followed by
Verschiebung. Frobenius pulls back the parameter on the twist to z^2, so
the quadratic coefficient gives the scalar of Verschiebung on the
invariant differential. Thus the Hasse section has coefficient 1 - b
in the standard trivialization modulo 2.
https://msp.org/agt/2016/16-5/agt-v16-n5-p01-p.pdf

On the principal open where Δ * scale(b) is invertible, use the standard
invariant differential divided by scale(b). The weight of the Hasse
section is p - 1 = 1, so in this trivialization it is represented by the
mod-2 reduction of displayHasse(b), as verified by the polynomial
identity in the statement. Completing the integral rings at (2) gives
the same rings as base-changing to ℤ₂ and then completing because the
quotients modulo 2^n agree, including after inverting 5. The reduction
equations in the statement specify the substitution of displayHasse(b)
for the Tate variable. Its image is the subring ℤ₂⟨H⟩ from the question.

The same chart contains the simple Hasse zero b = 1 and a smooth
ordinary point at a root of b^3 + b + 1. The proof gives two distinct
lifts of that ordinary point to the dual numbers over its residue
field. They agree on the Hasse coordinate and factor through the
special fiber, so they also obstruct étaleness of the formal schemes.
The scope is the arbitrary-open question. The supersingular
neighborhood in the proof of Lemma 3.3 is obtained by shrinking the
open to the étale locus, since a simple zero on the smooth special
fiber gives a nonzero differential there.
https://arxiv.org/pdf/1708.02785
-/

namespace OMA.S_mo_303921


def cubic {R : Type*} [CommRing R] (b : R) : R := b^3 + b + 1

def displayHasse {R : Type*} [CommRing R] (b : R) : R := 1 + b * cubic b ^ 2

def scale {R : Type*} [CommRing R] (b : R) : R := b^6 + b^5 + b^4 + b^3 + 1

def disc {R : Type*} [CommRing R] (b : R) : R := b^5 * (b^2 - 11*b - 1)

open Polynomial

abbrev P := Polynomial (ZMod 2)
noncomputable def denominator : P := disc X * scale X
abbrev Chart := Localization.Away denominator

noncomputable def coordinate : P →+* Chart :=
  (algebraMap P Chart).comp (Polynomial.eval₂RingHom C (displayHasse X))

section Completion

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

def twoIdeal (S : Type) [CommRing S] : Ideal S := Ideal.span {(2 : S)}

noncomputable def atTwoStage (f : A →+* B) (n : ℕ) :
    A ⧸ (twoIdeal A)^n →+* B ⧸ (twoIdeal B)^n :=
  Ideal.quotientMap _ f (by
    apply Ideal.map_le_iff_le_comap.mp
    rw [Ideal.map_pow]
    simp [twoIdeal, Ideal.map_span, map_ofNat])

noncomputable def completedStage (f : A →+* B) (n : ℕ) :
    AdicCompletion (twoIdeal A) A →+* B ⧸ (twoIdeal B)^n :=
  (atTwoStage f n).comp (AdicCompletion.evalₐ _ n).toRingHom

end Completion

abbrev IntegralPolynomial := Polynomial ℤ
noncomputable def integralDenominator : IntegralPolynomial := disc X * scale X
abbrev IntegralChart := Localization.Away integralDenominator

noncomputable def integralCoordinate : IntegralPolynomial →+* IntegralChart :=
  (algebraMap IntegralPolynomial IntegralChart).comp
    (Polynomial.eval₂RingHom C (displayHasse X))

theorem main :
    displayHasse (X : P) = (1 - X) * scale X ∧
      (∃ f : AdicCompletion (twoIdeal IntegralPolynomial) IntegralPolynomial →+*
          AdicCompletion (twoIdeal IntegralChart) IntegralChart,
        (∀ n x, AdicCompletion.evalₐ (twoIdeal IntegralChart) n (f x) =
          completedStage integralCoordinate n x) ∧
        ¬ f.range.subtype.FormallyUnramified) ∧
      denominator.eval 1 ≠ 0 ∧ (displayHasse (X : P)).eval 1 = 0 ∧
      (derivative (displayHasse (X : P))).eval 1 = 1 := by
  sorry

end OMA.S_mo_303921
