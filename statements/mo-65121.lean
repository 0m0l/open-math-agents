import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Characterisation of Bergman minimal domains

Source: Jaikrishnan, https://mathoverflow.net/questions/65121 (16 May 2011).
Credit: @DanielSiwecki

The question asks for the equivalence between minimality of a bounded
complex domain at t (among biholomorphic images with complex Jacobian
determinant one at t) and K(z,t) = 1/vol(D) for all z in D.

We express the latter by saying that the constant function 1/vol(D) is
the reproducing kernel section at t: it belongs to the Bergman space
and reproduces evaluation at t by integration against its conjugate.
This is the defining property of K(.,t), which uniquely determines its
values on D. Functions on domains are represented by ambient functions
with holomorphicity and inverse conditions imposed only on the domains.
The ambient Lebesgue measure is the product of the usual planar
Lebesgue measures. The image is not required to be bounded.
-/

namespace OMA.S_mo_65121

open MeasureTheory

abbrev CSpace (n : Nat) := Fin n -> Complex

def biholomorphic (n : Nat) (D E : Set (CSpace n))
    (F : CSpace n -> CSpace n) : Prop :=
  IsOpen E /\ IsConnected E /\
  DifferentiableOn Complex F D /\ Set.MapsTo F D E /\
  exists G : CSpace n -> CSpace n,
    DifferentiableOn Complex G E /\ Set.MapsTo G E D /\
    (forall z : CSpace n, z ∈ D -> G (F z) = z) /\
    (forall w : CSpace n, w ∈ E -> F (G w) = w)

def minimalAt (n : Nat) (D : Set (CSpace n)) (t : CSpace n) : Prop :=
  forall (E : Set (CSpace n)) (F : CSpace n -> CSpace n),
    biholomorphic n D E F -> LinearMap.det (fderiv Complex F t).toLinearMap = 1 ->
    volume D <= volume E

def bergmanSpace (n : Nat) (D : Set (CSpace n))
    (f : CSpace n -> Complex) : Prop :=
  DifferentiableOn Complex f D /\
  Integrable (fun z : CSpace n => norm (f z) ^ 2) (volume.restrict D)

def reproducingSection (n : Nat) (D : Set (CSpace n)) (t : CSpace n)
    (k : CSpace n -> Complex) : Prop :=
  bergmanSpace n D k /\
  forall f : CSpace n -> Complex, bergmanSpace n D f ->
    integral (volume.restrict D) (fun z => f z * star (k z)) = f t

theorem main : forall (n : Nat) (D : Set (CSpace n)) (t : CSpace n),
    0 < n -> IsOpen D -> IsConnected D -> Bornology.IsBounded D -> t ∈ D ->
    (minimalAt n D t <-> reproducingSection n D t
      (fun _ => 1 / Complex.ofReal (volume D).toReal)) := by
  sorry

end OMA.S_mo_65121