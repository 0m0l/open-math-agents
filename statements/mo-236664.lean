import Mathlib

/-!
# A Hartogs-type criterion for flatness

[Christophe's MathOverflow question](https://mathoverflow.net/questions/236664) asks
whether a smooth surjection from an open subset with complement of codimension at
least two induces a flat map from the ambient smooth affine connected complex variety
to the affinization of a smooth quasi-affine connected target with trivial class
group. It also asks whether requiring an affine target or a UFD of global
functions guarantees flatness.

All three answers are negative. Take the ambient variety to be affine eight-space,
the target to be affine three-space, and the open subset to be the union of the
principal opens of the coordinates `x` and `y`. Write the other six coordinates as
the two columns of a matrix with rows `(a,b)`, `(c,d)), `(e,f)`. The map
has coordinates `ax+by`, `cx+dy`, `ex+fy`.

The two polynomial rings give the affine schemes. The statement records their
smoothness over the complex numbers and connectedness of their prime spectra.
The ideal-height inequality expresses the codimension condition on the
complement of the open subset. Smoothness on its two principal affine charts
gives smoothness of the restriction, and surjectivity is on the prime spectra.
The ring map of global functions on the affine target is `pullback`, whose failure
of flatness gives the counterexample. The target is affine, hence quasi-affine.
Its coordinate ring is a UFD and its height-one prime ideals are principal.
For a noetherian normal domain, this is equivalent to triviality of the divisor
class group. Thus this example satisfies the stronger hypotheses of both variants.

[Pinaki's comment](https://mathoverflow.net/questions/236664#comment585658_236664)
suggests a finite-quotient counterexample to the general question. The polynomial
example here is a different construction covering all three questions. No
reference for this construction was found.
-/

namespace OMA.S_mo_236664

open MvPolynomial

abbrev TargetRing := MvPolynomial (Fin 3) ℂ

abbrev SourceRing := MvPolynomial (Bool ⊕ (Bool × Fin 3)) ℂ

noncomputable def coord (column : Bool) : SourceRing := X (Sum.inl column)

noncomputable def coeff (column : Bool) (row : Fin 3) : SourceRing :=
  X (Sum.inr (column, row))

noncomputable def pullback : TargetRing →+* SourceRing :=
  eval₂Hom C (fun row => coeff false row * coord false + coeff true row * coord true)

noncomputable def openPart : TopologicalSpace.Opens (PrimeSpectrum SourceRing) :=
  PrimeSpectrum.basicOpen (coord false) ⊔ PrimeSpectrum.basicOpen (coord true)

noncomputable def chart (column : Bool) : TargetRing →+* Localization.Away (coord column) :=
  (algebraMap SourceRing (Localization.Away (coord column))).comp pullback

theorem main :
    (C : ℂ →+* SourceRing).Smooth ∧
    (C : ℂ →+* TargetRing).Smooth ∧
    ConnectedSpace (PrimeSpectrum SourceRing) ∧
    ConnectedSpace (PrimeSpectrum TargetRing) ∧
    UniqueFactorizationMonoid TargetRing ∧
    (∀ p : Ideal TargetRing, p.IsPrime → p.height = 1 → p.IsPrincipal) ∧
    (∀ p : PrimeSpectrum SourceRing, p ∉ openPart → (2 : ℕ∞) ≤ p.asIdeal.height) ∧
    (chart false).Smooth ∧ (chart true).Smooth ∧
    Function.Surjective (fun p : openPart => PrimeSpectrum.comap pullback p.1) ∧
    ¬ pullback.Flat := by
  sorry

end OMA.S_mo_236664
