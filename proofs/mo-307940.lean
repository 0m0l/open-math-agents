import OMAStatements.S_mo_307940

/-- Splitting off the imbalance between a and b leaves a square in a+b and c. -/
theorem OMA.solution : type_of% @OMA.S_mo_307940.main := by
  intro a b c ha hb hc
  nlinarith only [mul_nonneg (sq_nonneg (a+b-2*c)) (show 0 ≤ 4*a+4*b+c by positivity),
    mul_nonneg hc (sq_nonneg (a-b))]
