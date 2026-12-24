import Mathlib

/-!
# Deminormal and Gorenstein

Source: https://mathoverflow.net/questions/281854
Reference for deminormal: Jeremy Berquist, Singularities on Demi-Normal Varieties (arXiv:1506.02002)

Let X be an irreducible deminormal variety (over an algebraically closed field of characteristic 0)
such that the normalization of X is Gorenstein. Does it follow that X is also Gorenstein?
-/

namespace OMA.S_mo_281854

/-- A commutative ring `A` is a Gorenstein local ring if it is Noetherian, local, and has
finite self-injective dimension. -/
def IsGorensteinLocal (A : Type) [CommRing A] : Prop :=
  IsNoetherianRing A ∧ IsLocalRing A ∧
    ∃ d : ℕ, CategoryTheory.HasInjectiveDimensionLE (ModuleCat.of A A) d

/-- A commutative ring `R` is Gorenstein if its localization at every prime ideal is a
Gorenstein local ring. -/
def IsGorensteinRing (R : Type) [CommRing R] : Prop :=
  ∀ P : PrimeSpectrum R, IsGorensteinLocal (Localization.AtPrime P.asIdeal)

/-- Serre's condition `S₂`: for every prime ideal `P` of `R` and every `n ≤ 2` with `n ≤ ht(P)`,
the local ring `R_P` contains an `R_P`-regular sequence of length `n` in its maximal ideal. -/
def SatisfiesS2 (R : Type) [CommRing R] : Prop :=
  ∀ (P : PrimeSpectrum R) (n : ℕ),
    n ≤ 2 → (n : ℕ∞) ≤ P.asIdeal.height →
    ∃ rs : List (Localization.AtPrime P.asIdeal),
      rs.length = n ∧
      (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal)) ∧
      RingTheory.Sequence.IsRegular (Localization.AtPrime P.asIdeal) rs

/-- Condition `G₁` (Gorenstein in codimension ≤ 1): for every prime ideal `P` of height ≤ 1,
the local ring `R_P` is a Gorenstein local ring. -/
def SatisfiesG1 (R : Type) [CommRing R] : Prop :=
  ∀ P : PrimeSpectrum R, P.asIdeal.height ≤ 1 →
    IsGorensteinLocal (Localization.AtPrime P.asIdeal)

/-- An integral domain `R` is seminormal if every element `a ∈ Frac(R)` satisfying `a² ∈ R`
and `a³ ∈ R` already lies in `R` (Swan's characterization of seminormality in the normalization). -/
def IsSeminormal (R : Type) [CommRing R] [IsDomain R] : Prop :=
  ∀ a : FractionRing R,
    a ^ 2 ∈ (algebraMap R (FractionRing R)).range →
    a ^ 3 ∈ (algebraMap R (FractionRing R)).range →
    a ∈ (algebraMap R (FractionRing R)).range

/-- An integral domain `R` is deminormal (Berquist, arXiv:1506.02002) if it satisfies `S₂`, `G₁`,
and is seminormal. -/
def IsDeminormal (R : Type) [CommRing R] [IsDomain R] : Prop :=
  SatisfiesS2 R ∧ SatisfiesG1 R ∧ IsSeminormal R

/-- MathOverflow 281854: if `X = Spec R` is an irreducible affine deminormal variety over an
algebraically closed field `k` of characteristic 0 whose normalization is Gorenstein, must `X`
be Gorenstein? -/
theorem main :
    ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
      (R : Type) [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R],
      IsDeminormal R →
      IsGorensteinRing (integralClosure R (FractionRing R)) →
      IsGorensteinRing R := by
  sorry

end OMA.S_mo_281854
