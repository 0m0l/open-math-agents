import OMAStatements.S_oeis_a155051
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a155051.main := by
  intro S G h _ g n e
  have d := congrArg (d⁄dX ℚ) (by grind : S*S = 1 - (X+X)*(X+X))
  simp at d
  have h k := congrArg (coeff (k+2)) (by grind : 2*d⁄dX ℚ S = X*(8*(X*d⁄dX ℚ S - S)))
  have g k := congrArg (coeff (k+3)) (by grind : X*(X*(2*(G - X*G)) + S - 1) = 1 - S)
  obtain _|_|_|m := n <;> simp [← map_ofNat C, coeff_derivative] at *
  grind
