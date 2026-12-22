import OMAStatements.S_oeis_a132364
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a132364.main := fun
  | S, c, G, s, _, h, a, m+4, _ => by
    have d := congrArg (d⁄dX ℚ) (by linear_combination s : S*S = 1-X-X-X-X)
    simp [Derivation.leibniz] at d
    have k := congrArg (coeff (m+2)) (by linear_combination S*d - 2*d⁄dX ℚ S*s : 2•d⁄dX ℚ S + 4•S = 8•(X*d⁄dX ℚ S))
    have g k := congrArg (coeff (k+3)) (by linear_combination (2-X-X*S)*(2*a+G*X*h) + G*X^2*s : 4•(G + X*(X*(X*G)-G) - 1) + 2•(X*(1+S)) = 0)
    simp [coeff_derivative, coeff_one, -nsmul_eq_mul] at k g ⊢
    linear_combination k/4 - (m+3)/4*g (m+1) + (m+3/2)*g m
