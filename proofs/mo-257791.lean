import OMAStatements.S_mo_257791
import Mathlib

-- Problem: mo-257791
-- Upstream: https://mathoverflow.net/questions/257791
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open scoped nonZeroDivisors

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257791.main) := by
  intro h
  have : Module.Finite ℤ ℚ := by
    apply h
    · exact IsLocalization.bijective_linearMap_mul' ℤ⁰ ℚ
    · intro P hP
      have : IsLocalization.AtPrime (Localization.AtPrime P)
          (P.comap (algebraMap ℤ ℚ)) :=
        IsLocalization.isLocalization_isLocalization_atPrime_isLocalization ℤ⁰ _ P
      exact ⟨IsLocalization.algEquiv (P.comap (algebraMap ℤ ℚ)).primeCompl _ _⟩
  exact Int.not_isField (isField_of_isIntegral_of_isField
    (FaithfulSMul.algebraMap_injective ℤ ℚ) (Field.toIsField ℚ))
