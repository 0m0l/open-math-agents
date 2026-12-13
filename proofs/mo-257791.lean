import OMAStatements.S_mo_257791
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

open scoped nonZeroDivisors

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257791.main) := by
  intro h
  haveI : Module.Finite ℤ ℚ := by
    apply h ℤ ℚ
    · exact IsLocalization.bijective_linearMap_mul' ℤ⁰ ℚ
    · intro P hP
      haveI : IsLocalization.AtPrime (Localization.AtPrime P)
          (P.comap (algebraMap ℤ ℚ)) :=
        IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
          ℤ⁰ (Localization.AtPrime P) P
      exact ⟨IsLocalization.algEquiv (P.comap (algebraMap ℤ ℚ)).primeCompl _ _⟩
  exact Int.not_isField (isField_of_isIntegral_of_isField
    (IsFractionRing.injective ℤ ℚ) (Field.toIsField ℚ))
