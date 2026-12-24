import Mathlib

/-!
# Fraction fields of strict henselizations of DVRs

Source: https://mathoverflow.net/questions/313024 (Minseon Shin, 17 October 2018)
Credit: @sobrien032

Question (MathOverflow 313024).

> Let $A_{1},A_{2}$ be discrete valuation rings whose fraction fields are isomorphic. Let $A_{i}^{\mathrm{sh}}$ be the strict henselization of $A_{i}$, and let $K_{i}$ be the fraction field of $A_{i}^{\mathrm{sh}}$. Are $K_{1},K_{2}$ isomorphic?

`main` states the affirmative answer.

* `A₁` and `A₂` range over discrete valuation rings in the usual nonfield sense.
  `F₁` and `F₂` are their fraction fields, given by Mathlib's `IsFractionRing`.
* For a DVR `A` with fraction field `F`, take a separable closure `L` of `F` and a
  prime `P` of the integral closure of `A` in `L` lying above the maximal ideal of `A`.
  The fraction field of the strict henselization is modeled by the fixed field of the
  inertia subgroup at `P`. In this standard description, the decomposition group fixes
  the henselization's fraction field, and the inertia subgroup is the kernel of its action
  on the residue field. Passing from the henselization to the strict henselization adjoins
  the unramified lifts of the finite separable residue field extensions, giving the inertia
  fixed field. The prime `P` realizes a choice of extension of the valuation, and the
  resulting field is independent of the choices up to isomorphism.
* Both isomorphisms are abstract field isomorphisms, expressed by `Nonempty` of `RingEquiv`.
  They need no specified compatibility with the base fields, valuations or residue fields.
* The full question is stated. The asker's subsequent comment about equicharacteristic
  examples is a follow-up outside the original question.
-/

namespace OMA.S_mo_313024

/-- The inertia fixed field for a prime `P` above the closed point of a DVR. -/
noncomputable def strictHenselFraction (A K L : Type*) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsSepClosure K L]
    (P : Ideal (integralClosure A L)) : IntermediateField K L :=
  IntermediateField.fixedField (P.inertia (L ≃ₐ[K] L))

theorem main : ∀ (A₁ A₂ : Type) [CommRing A₁] [CommRing A₂] [IsDomain A₁] [IsDomain A₂]
    [IsDiscreteValuationRing A₁] [IsDiscreteValuationRing A₂]
    (F₁ F₂ : Type) [Field F₁] [Field F₂] [Algebra A₁ F₁] [Algebra A₂ F₂]
    [IsFractionRing A₁ F₁] [IsFractionRing A₂ F₂]
    (L₁ L₂ : Type) [Field L₁] [Field L₂] [Algebra F₁ L₁] [Algebra F₂ L₂]
    [Algebra A₁ L₁] [Algebra A₂ L₂] [IsScalarTower A₁ F₁ L₁] [IsScalarTower A₂ F₂ L₂]
    [IsSepClosure F₁ L₁] [IsSepClosure F₂ L₂]
    (P₁ : (IsLocalRing.maximalIdeal A₁).primesOver (integralClosure A₁ L₁))
    (P₂ : (IsLocalRing.maximalIdeal A₂).primesOver (integralClosure A₂ L₂)),
    Nonempty (F₁ ≃+* F₂) →
    Nonempty (strictHenselFraction A₁ F₁ L₁ P₁.1 ≃+* strictHenselFraction A₂ F₂ L₂ P₂.1) := by
  sorry

end OMA.S_mo_313024
