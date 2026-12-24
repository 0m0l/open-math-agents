import Mathlib

/-!
# Localization at a maximal ideal of the integral closure of a valuation ring

Source: https://mathoverflow.net/questions/327967
Author: Zoorado (MathOverflow, 2019-04-13, CC BY-SA 4.0).
Credit: @Andyi955

Let `L / K` be an algebraic extension of fields, let `R` be a valuation ring of `K`,
and let `Rbar` be the integral closure of `R` in `L`. For any maximal ideal `m` of `Rbar`,
the localization `Rbar_m` is a valuation ring of `L`: both `Localization.AtPrime m` is a
`ValuationRing` and its realization `LocalSubring.ofPrime Rbar.toSubring m` inside `L`
is a `ValuationSubring L` (equivalently, a valuation ring with fraction field `L`).
-/

namespace OMA.S_mo_327967

theorem main :
    ∀ {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
      (R : ValuationSubring K) (m : Ideal (integralClosure R L)) [m.IsMaximal],
      ValuationRing (Localization.AtPrime m) ∧
        ∃ V : ValuationSubring L,
          V.toSubring = (LocalSubring.ofPrime (integralClosure R L).toSubring m).toSubring := by
  sorry

end OMA.S_mo_327967
