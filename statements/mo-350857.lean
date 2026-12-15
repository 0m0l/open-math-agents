import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.Algebra.Module.LocalizedModule.Basic

import Mathlib.RingTheory.FinitePresentation

/-!
# The affine flat locus without points

Source: https://mathoverflow.net/questions/350857/

This answers the explicitly requested constructive formulation of Proposition 2a,
not the separate question about support. A multiplicative set tests whether one
can clear the denominators in each finite relation. The openness assertion asks
for one principal localization that works for all relations, under the original
finite-presentation hypotheses. Its formulation quantifies over no prime ideals.

The comparison theorem verifies the localization test, the radical-ideal formula
for flat principal opens, and the equivalence with the usual prime-by-prime
openness assertion. The last equivalence is a classical comparison. The theorem
here concerns the formulation, as requested in the source, rather than claiming
an intuitionistic proof of the finite-presentation openness theorem.
-/

open scoped BigOperators

namespace OMA.S_mo_350857

variable {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]

def LocalizedFlatnessTest (M : Type*) [AddCommGroup M] [Module A M] [Module B M]
    (S : Submonoid B) : Prop :=
  ∀ (n : ℕ) (a : Fin n → A) (m : Fin n → M),
    (∑ i, a i • m i) = 0 → ∃ s : S, Module.IsTrivialRelation a (fun i => (s : B) • m i)

/-- The ideal of scalars making a specified relation admit the flatness factorization. -/
def relationAnnihilator {n : ℕ} (a : Fin n → A) (m : Fin n → M) : Ideal B where
  carrier := {b | Module.IsTrivialRelation a (fun i => b • m i)}
  zero_mem' := by
    refine ⟨0, fun _ => Fin.elim0, Fin.elim0, ?_, fun j => Fin.elim0 j⟩
    intro i
    simp
  add_mem' := by
    rintro b c ⟨k, u, y, hby, hbu⟩ ⟨l, v, z, hcz, hcv⟩
    refine ⟨k + l, fun i => Fin.addCases (u i) (v i), Fin.addCases y z, ?_, ?_⟩
    · intro i
      simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
        add_smul, hby i, hcz i]
    · intro j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa only [Fin.addCases_left] using hbu j
      · simpa only [Fin.addCases_right] using hcv j
  smul_mem' := by
    rintro b c ⟨k, u, y, hcy, hcu⟩
    refine ⟨k, u, fun j => b • y j, ?_, hcu⟩
    intro i
    simpa only [smul_eq_mul, mul_smul, Finset.smul_sum, smul_comm b (u i _)]
      using congrArg (b • ·) (hcy i)

/-- The radical ideal representing the largest open where `M` is `A`-flat. -/
def flatLocusIdeal (A M : Type*) [CommRing A] [Algebra A B] [AddCommGroup M]
    [Module A M] [Module B M] [IsScalarTower A B M] : Ideal B :=
  ⨅ (n : ℕ) (a : Fin n → A) (m : {m : Fin n → M // (∑ i, a i • m i) = 0}),
    (relationAnnihilator (B := B) a m.1).radical

/-- Point-free formulation of affine openness (MO 350857, Proposition 2a).
For finitely presented `A → B` and `M`, a flat localization admits one flat
principal localization indexed by a denominator. -/
def FlatOpennessWithoutPoints (A M : Type*) [CommRing A] [Algebra A B] [AddCommGroup M]
    [Module A M] [Module B M] [IsScalarTower A B M] : Prop :=
  ∀ S : Submonoid B, LocalizedFlatnessTest (A := A) M S →
    ∃ b : S, (b : B) ∈ flatLocusIdeal A M

/-- The original finite-presentation hypotheses in the point-free formulation. -/
def AffineOpennessWithoutPoints (A M : Type*) [CommRing A] [Algebra A B]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] : Prop :=
  (Algebra.FinitePresentation A B ∧ Module.FinitePresentation B M) →
    FlatOpennessWithoutPoints (B := B) A M

/-- The usual affine openness test expressed using the equational localization
predicate. The first clause of `main` identifies that predicate with flatness. -/
def AffineOpennessAtPrimes (A M : Type*) [CommRing A] [Algebra A B]
    [AddCommGroup M] [Module A M] [Module B M] : Prop :=
  (Algebra.FinitePresentation A B ∧ Module.FinitePresentation B M) →
    ∀ (p : Ideal B) [p.IsPrime], LocalizedFlatnessTest (A := A) M p.primeCompl →
      ∃ b : B, b ∉ p ∧ LocalizedFlatnessTest (A := A) M (Submonoid.powers b)

variable {N : Type*} [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]

theorem main :
    (∀ (S : Submonoid B) (f : M →ₗ[B] N) [IsLocalizedModule S f],
      LocalizedFlatnessTest (A := A) M S ↔ Module.Flat A N) ∧
    (∀ b : B, b ∈ flatLocusIdeal A M ↔
      LocalizedFlatnessTest (A := A) M (Submonoid.powers b)) ∧
    (AffineOpennessWithoutPoints (B := B) A M ↔ AffineOpennessAtPrimes (B := B) A M) := by
  sorry

end OMA.S_mo_350857
