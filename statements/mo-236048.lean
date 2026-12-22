import Mathlib

/-!
# Number of free summands of finite local extensions

Source: https://mathoverflow.net/questions/236048 (Karl Schwede, 13 April 2016)
Credit: @sobrien032

Question. Does anyone know of such examples where $S$, when viewed as an $R$-module,
has more than 1 free $R$-summand?

`main` states that such an extension exists.

Conventions:
* A normal local domain is a Noetherian integrally closed local domain, as in
  Karl Schwede's answer (https://mathoverflow.net/a/242427). The inclusion is an
  injective local algebra map, and finite means module-finite. Both ring types
  are universe-polymorphic.
* `PuncturedEtale` uses Mathlib's `Algebra.Etale` after base localization at each
  prime other than the maximal ideal of the base. The closed point of the
  target is the only point over the closed point of the base, since the
  extension is finite and the target is local.
* The second bullet requires failure of flatness at the closed point, as
  indicated by the author's explanation that dropping it allows flat
  extensions. Localization at the maximal ideals of the two local rings
  leaves the map unchanged, so this is `¬ Module.Flat R S`. Étaleness at that
  point would imply flatness there.
* Equal residue fields means the map induced by the inclusion is an
  isomorphism. Both fields are Mathlib's residue fields of local rings.
* More than one free summand means that two copies of the base module split
  off simultaneously. The retraction and section in `HasTwoFreeSummands` give
  a direct sum with the kernel of the retraction.
* The request for someone to supply an example is expressed as existence.
  The remarks on dropping hypotheses are explanatory context.
-/

universe u v

namespace OMA.S_mo_236048

open Algebra IsLocalRing

/-- The finite morphism is étale over every point of the punctured base spectrum. -/
def PuncturedEtale (R S : Type*) [CommRing R] [CommRing S] [IsLocalRing R]
    [Algebra R S] : Prop :=
  ∀ p : PrimeSpectrum R, p.asIdeal ≠ maximalIdeal R →
    Algebra.Etale (Localization.AtPrime p.asIdeal)
      (Localization (Algebra.algebraMapSubmonoid S p.asIdeal.primeCompl))

/-- The product of two copies of the base module is a retract of the extension module. -/
def HasTwoFreeSummands (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∃ (proj : S →ₗ[R] R × R) (incl : (R × R) →ₗ[R] S), proj.comp incl = LinearMap.id

/-- There exists an extension as in the question with two free summands. -/
theorem main :
    ∃ (R : Type u) (S : Type v) (_ : CommRing R) (_ : CommRing S)
      (_ : IsDomain R) (_ : IsDomain S) (_ : IsNoetherianRing R) (_ : IsNoetherianRing S)
      (_ : IsIntegrallyClosed R) (_ : IsIntegrallyClosed S)
      (_ : IsLocalRing R) (_ : IsLocalRing S) (_ : Algebra R S)
      (_ : IsLocalHom (algebraMap R S)),
      Function.Injective (algebraMap R S) ∧ Module.Finite R S ∧ PuncturedEtale R S ∧
        (¬ Module.Flat R S) ∧ Function.Bijective (ResidueField.map (algebraMap R S)) ∧
        HasTwoFreeSummands R S := by
  sorry

end OMA.S_mo_236048
