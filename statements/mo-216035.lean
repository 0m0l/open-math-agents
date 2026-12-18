import Mathlib

/-!
# Unibranch partial normalization

Let R be a local integral domain with maximal ideal m, fraction field K, and normalization R' in K.
Does there always exist a minimal intermediate ring R^u between R and R' such that all
localizations of R^u at maximal ideals lying over m are unibranch (meaning their integral closure
in their fraction field is a local ring)?

Source: https://mathoverflow.net/questions/216035
-/

namespace OMA.S_mo_216035

/-- An intermediate ring S between R and its normalization R' in FractionRing R is unibranch
above the maximal ideal of R if for every maximal ideal P of S lying over the maximal ideal
of R, the normalization of the localization S_P is a local ring. -/
def IsUnibranchAbove (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
    (S : Subalgebra R (FractionRing R)) : Prop :=
  S ≤ integralClosure R (FractionRing R) ∧
  ∀ (P : Ideal S) [P.IsMaximal],
    P.comap (algebraMap R S) = IsLocalRing.maximalIdeal R →
    IsLocalRing (integralClosure (Localization.AtPrime P) (FractionRing (Localization.AtPrime P)))

/-- Does every local integral domain R admit a minimal intermediate ring between R and its
normalization that is unibranch above the maximal ideal of R? -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R],
      ∃ S : Subalgebra R (FractionRing R),
        IsUnibranchAbove R S ∧
        ∀ T : Subalgebra R (FractionRing R), IsUnibranchAbove R T → T ≤ S → T = S := by
  sorry

end OMA.S_mo_216035
