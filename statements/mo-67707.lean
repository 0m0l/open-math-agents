import Mathlib

/-!
# Unibranch rings

Source: https://mathoverflow.net/questions/67707
Credit: @aysms

Question (as posed): call a noetherian local ring `A` unibranch if it is a domain and the
normalization map is finite and induces a bijection on spectra. Is this property preserved when
one completes at the maximal ideal of `A`? (What about being geometrically unibranch?)

Conventions.
* Unibranch is exactly the source's definition: `A` is a domain, its normalization
  `A' = integralClosure A (Frac A)` is a finite `A`-module, and `Spec A' → Spec A` is bijective.
* The completion of `A` at its maximal ideal `𝔪` is `AdicCompletion 𝔪 A` with its ring structure;
  it is again a noetherian local ring, so the source's definition applies to it.
* Only the first question is stated. The follow-up about geometric unibranchness is a separate
  variant whose definition the source does not spell out.
* The statement records the affirmative answer, as the question is posed.
-/

namespace OMA.S_mo_67707

universe u

/-- The source's notion of a unibranch ring: a domain whose normalization is finite and induces a
bijection on prime spectra. -/
def IsUnibranch (A : Type u) [CommRing A] : Prop :=
  IsDomain A ∧ Module.Finite A (integralClosure A (FractionRing A)) ∧
    Function.Bijective
      (PrimeSpectrum.comap (algebraMap A (integralClosure A (FractionRing A))))

theorem main :
    ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
      IsUnibranch A → IsUnibranch (AdicCompletion (IsLocalRing.maximalIdeal A) A) := by
  sorry

end OMA.S_mo_67707
