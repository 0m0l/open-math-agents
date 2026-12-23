import OMAStatements.S_mo_144285
import Mathlib

open OMA.S_mo_144285 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144285.main) := by
  intro h
  have h1 := h 2 3 Nat.prime_two (by norm_num)
    (by norm_num [modelDenominator, eulerDenominator])
    (by norm_num [modelDenominator, eulerDenominator, reflect])
  norm_num [zetaQuotient, goodDenominator, modelDenominator, eulerDenominator, reflect] at h1
