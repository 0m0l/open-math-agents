import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.Tactic

namespace OMA.S_mo_230541

/-!
# A connected finite étale cover with a completely split closed fibre

Source: https://mathoverflow.net/questions/230541/

This answers Question 2's request for a counterexample, including the follow-up
asking for a trait. Work with the discrete valuation ring A = ℤ localized at
(5) and the algebra B = A[X]/(X² + 1). The algebraic statement gives a
connected finite étale map Spec B → Spec A that is not an isomorphism,
with completely split fibre over the unique closed point. The residue field
is the prime field of order five, so the displayed ring decomposition
identifies its structural map with the diagonal.
-/

open Polynomial

def primeOverFive : Ideal ℤ := Ideal.span {(5 : ℤ)}

instance : primeOverFive.IsPrime := by
  unfold primeOverFive
  exact (Ideal.span_singleton_prime (by norm_num : (5 : ℤ) ≠ 0)).2 (by norm_num)

abbrev Base := Localization.AtPrime primeOverFive

noncomputable def quadratic (R : Type*) [CommRing R] : R[X] := X ^ 2 + 1

abbrev Cover := AdjoinRoot (quadratic Base)

theorem main :
    IsDiscreteValuationRing Base ∧ IsDomain Cover ∧ Module.Finite Base Cover ∧
    Algebra.Etale Base Cover ∧ ¬ Function.Surjective (algebraMap Base Cover) ∧
    Nonempty ((Cover ⧸ (IsLocalRing.maximalIdeal Base).map (algebraMap Base Cover)) ≃+*
      IsLocalRing.ResidueField Base × IsLocalRing.ResidueField Base) := by
  sorry

end OMA.S_mo_230541
