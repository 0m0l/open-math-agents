import Mathlib

/-!
# Integral domain with flat simple overrings in its fraction field

Source: https://mathoverflow.net/questions/296768
Credit: @Andyi955

Let `R` be an integral domain with fraction field `K`. If for every `u : K`, the subring
`R[u]` of `K` (formalized as the `R`-subalgebra `Algebra.adjoin R ({u} : Set K)`) is a
flat `R`-module, then `R` is a Prüfer domain, i.e., for every maximal ideal `m` of `R`,
the localization `Localization.AtPrime m` is a valuation ring.
-/

namespace OMA.S_mo_296768

/-- An integral domain `R` is a Prüfer domain if its localization at every maximal ideal is a
valuation ring. -/
def IsPruferDomain (R : Type*) [CommRing R] [IsDomain R] : Prop :=
  ∀ (m : Ideal R) [m.IsMaximal], ValuationRing (Localization.AtPrime m)

theorem main :
    ∀ (R : Type*) [CommRing R] [IsDomain R]
      (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K],
      (∀ u : K, Module.Flat R (Algebra.adjoin R ({u} : Set K))) →
      IsPruferDomain R := by
  sorry

end OMA.S_mo_296768
