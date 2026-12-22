import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.GroupTheory.Index

/-!
The component count and incidence test on every affine chart of the
normalization in MO 430794. Write A for a normal affine chart meeting Z,
p for its prime defining Z, B for its integral closure in the Galois field,
and G for the deck group. We use the invariant-ring description A = B^G.
The answer uses one prime P over p and its decomposition subgroup, not
just the abstract group G.

We show that every minimal prime of the actual extended ideal lies over p,
so there are no components confined to a proper closed subset of Z.
Thus the generic branches are the component labels on each chart meeting
Z. We count irreducible components in the scheme-theoretic inverse image's
underlying closed space and give the intersection locus and its emptiness
test on each chart. These formulas do not require Z to be smooth.
-/

namespace OMA.S_mo_430794

open scoped Pointwise
open PrimeSpectrum

theorem main :
    ∀ (A B G : Type) [CommRing A] [CommRing B] [Algebra A B]
      [IsIntegrallyClosed A] [IsDomain B] [FaithfulSMul A B]
      [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
      [Algebra.IsInvariant A B G]
      (p : Ideal A) [p.IsPrime] (P : Ideal B) [P.IsPrime] [P.LiesOver p],
      let I := p.map (algebraMap A B)
      I.minimalPrimes = MulAction.orbit G P ∧
      Nat.card (irreducibleComponents (zeroLocus (I : Set B))) =
        (MulAction.stabilizer G P).index ∧
      ∀ Q ∈ I.minimalPrimes, ∀ R ∈ I.minimalPrimes,
        (zeroLocus (Q : Set B) ∩ zeroLocus (R : Set B) =
          zeroLocus ((Q ⊔ R : Ideal B) : Set B)) ∧
        ((zeroLocus (Q : Set B) ∩ zeroLocus (R : Set B) = ∅) ↔ Q ⊔ R = ⊤) := by
  sorry

end OMA.S_mo_430794
