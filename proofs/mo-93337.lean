import OMAStatements.S_mo_93337

theorem OMA.solution : type_of% @OMA.S_mo_93337.main := by
  intro a b c d h1 h2
  have hsq : (a * d - b * c) ^ 2 + 4 * (a * b) ^ 2 = 0 := by
    linear_combination (a * d + b * c) * h2 + 4 * (a * b) * h1
  nlinarith [sq_nonneg (a * d - b * c), sq_nonneg (a * b)]
