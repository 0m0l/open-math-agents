import Mathlib

/-!
# Unique divisibility of Chow groups in high codimension

Source: https://mathoverflow.net/questions/293301

For every smooth affine variety of dimension d ≥ 2 over an algebraically
closed field, and every codimension i > ⌊d/2⌋, is CH^i(X) uniquely divisible?
Here unique divisibility means that for each positive integer m and each
class z, there is exactly one class w with m • w = z.

We take the smooth version proposed in the question and the lower dimension
bound from Matthias Wendt's clarification. An integral smooth K-algebra R
represents the affine variety Spec R. Smoothness includes finite presentation.
The field and coordinate ring are taken in a common universe. No restriction
on the characteristic is imposed. In the inequality, d / 2 is floor division
in ℕ. There are no cycles of codimension greater than d. The case i = d is
included, as in the stated inequality.

The cycle and rational equivalence definitions follow mo-334455. Prime ideals
of height i represent integral subvarieties of codimension i. The local length
gives the order of a regular function on an integral codimension-(i - 1)
subvariety. Every nonzero rational function on such an affine subvariety is
a ratio of two nonzero regular functions, so regular-function divisors
generate the full rational equivalence subgroup.
-/

namespace OMA.S_mo_293301

universe u

/-- Integral cycles on the spectrum of R, graded by codimension. -/
abbrev Cycles (R : Type*) [CommRing R] (i : ℕ) :=
  {q : PrimeSpectrum R // q.asIdeal.height = i} →₀ ℤ

/-- The coefficient at q of the divisor of f on the closed subvariety V(p). -/
noncomputable def divisorCoefficient {R : Type*} [CommRing R]
    (p q : PrimeSpectrum R) (f : R ⧸ p.asIdeal) : ℤ := by
  classical
  exact if h : p.asIdeal ≤ q.asIdeal then
    letI : q.asIdeal.IsPrime := q.isPrime
    let qOnV := q.asIdeal.map (Ideal.Quotient.mk p.asIdeal)
    letI : qOnV.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime h
    let A := Localization.AtPrime qOnV
    let fLocal := algebraMap (R ⧸ p.asIdeal) A f
    ((Module.length A (A ⧸ Ideal.span {fLocal})).toNat : ℤ)
  else 0

/-- Principal divisors on codimension-(i - 1) subvarieties generate rational equivalence. -/
noncomputable def rationalEquivalence (R : Type*) [CommRing R] (i : ℕ) :
    Submodule ℤ (Cycles R i) :=
  Submodule.span ℤ {z | ∃ (p : PrimeSpectrum R) (f : R ⧸ p.asIdeal),
    p.asIdeal.height + 1 = i ∧ f ≠ 0 ∧
    ∀ q : {q : PrimeSpectrum R // q.asIdeal.height = i},
      z q = divisorCoefficient p q.1 f}

/-- The usual codimension-i Chow group of the smooth affine variety Spec R. -/
abbrev ChowGroup (R : Type*) [CommRing R] (i : ℕ) :=
  Cycles R i ⧸ rationalEquivalence R i

theorem main : ∀ (K : Type u) [Field K] [IsAlgClosed K]
    (R : Type u) [CommRing R] [IsDomain R] [Algebra K R] [Algebra.Smooth K R]
    (d i : ℕ), ringKrullDim R = d → 2 ≤ d → d / 2 < i →
    ∀ (m : ℕ), 0 < m → ∀ z : ChowGroup R i, ∃! w : ChowGroup R i, m • w = z := by
  sorry

end OMA.S_mo_293301
