import OMAStatements.S_mo_144285

open OMA.S_mo_144285

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144285.main) := by
  intro h
  specialize h 2 2 Nat.prime_two (by norm_num)
  norm_num [zetaQuotient, goodDenominator, modelDenominator, eulerDenominator, reflect] at h
