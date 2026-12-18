import OMAStatements.S_mo_337202

theorem OMA.solution : type_of% @OMA.S_mo_337202.main := by
  intro a b c d h1 h2 h3
  nlinarith [sq_nonneg (a*d - b*c), sq_nonneg (a*c-b*d), sq_nonneg (a*b-c*d), sq_nonneg (a*d+b*c), sq_nonneg (a-d), sq_nonneg (b-c), sq_nonneg (a+d), sq_nonneg (b+c)]
