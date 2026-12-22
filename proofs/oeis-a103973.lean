import OMAStatements.S_oeis_a103973
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a103973.main := fun
  | S, G, p, h, q, m+3, _ => by
    have r := congr(d⁄dX ℚ $p)
    simp [show d⁄dX ℚ 8 = 0 from derivative_C] at r
    -- Apply the product rule to S·X to express [X^k](X·S') as k·[X^k]S.
    have := coeff_derivative (S * X)
    -- Cancel the unit S before taking coefficients in both identities.
    have c A B (t : S * A = S * B) k := congr(coeff (k+1) $(mul_left_cancel₀ (by grind) t))
    have := c (2 • d⁄dX ℚ S) (16 • (X * d⁄dX ℚ S - S) * X) (by linear_combination (1-8*X^2)*r + 16*X*p)
    have := c (2 • (G + X * d⁄dX ℚ S - S) * X) (1 - S) (by linear_combination q + (1-2*X)*p + X^2*r)
    simp [-nsmul_eq_mul, coeff_derivative] at *
    grind

