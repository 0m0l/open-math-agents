import OMAStatements.S_mo_428599

/-!
# Reduction R1 of mo-428599 (coherence of the completed formal stalk)

Credit: @bigdegenenergy

Split along whether the valuation ring `K⁺ = v.valuationSubring` is noetherian
(for a rank-one valuation: whether the value group is discrete, i.e. `K⁺` is a DVR).

* H1 (provable now, classical commutative algebra): for any noetherian ring `R`
  and any `t : R`, the `(t)`-adic completion of `R` is coherent. Indeed the
  `I`-adic completion of a noetherian ring is noetherian, and a noetherian ring
  is coherent (every ideal is finitely presented).
* H2 (open remainder): the statement in the non-noetherian (dense value group)
  case, likely via Fujiwara–Kato / Gabber–Ramero coherence results.

Combination: if `K⁺` is noetherian, `A` is smooth hence of finite presentation,
hence of finite type over `K⁺`, so noetherian by Hilbert's basis theorem; its
localization `Aₚ` is noetherian; apply H1 to `Aₚ` and `t`. Otherwise apply H2.
-/

namespace OMA.R_mo_428599_R1

/-- Discrete/noetherian slice: adic completions of noetherian rings at a
principal ideal are coherent. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (t : R),
    OMA.S_mo_428599.CoherentRing (AdicCompletion (Ideal.span {t}) R)

/-- Open remainder: the non-noetherian (dense value group) case. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] (v : Valuation K NNReal) (π : v.valuationSubring),
    ¬ IsNoetherianRing v.valuationSubring →
    0 < v (π : K) → v (π : K) < 1 →
    IsAdicComplete (Ideal.span {π}) v.valuationSubring →
    ∀ (A : Type) [CommRing A] [Algebra v.valuationSubring A]
      [Algebra.Smooth v.valuationSubring A] (p : PrimeSpectrum A),
      p.asIdeal.IsMaximal → algebraMap v.valuationSubring A π ∈ p.asIdeal →
      OMA.S_mo_428599.CoherentRing
        (AdicCompletion (Ideal.span {algebraMap A (Localization.AtPrime p.asIdeal)
          (algebraMap v.valuationSubring A π)}) (Localization.AtPrime p.asIdeal))

theorem main : H1 → H2 → type_of% @OMA.S_mo_428599.main := by
  intro h1 h2 K _ v π h0 hlt hc A _ _ _ p hm hp
  by_cases hN : IsNoetherianRing v.valuationSubring
  · haveI := hN
    haveI : Algebra.FinitePresentation v.valuationSubring A := inferInstance
    haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing v.valuationSubring A
    haveI : IsNoetherianRing (Localization.AtPrime p.asIdeal) :=
      IsLocalization.isNoetherianRing p.asIdeal.primeCompl _ inferInstance
    exact h1 _ _
  · exact h2 K v π hN h0 hlt hc A p hm hp

end OMA.R_mo_428599_R1
