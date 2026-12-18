import OMAStatements.S_oeis_a234269
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a234269.main :=
  fun | S, G, a, b, c, m+4, _ => by
          have ⟨V, v⟩ : S ∣ X^2 := (isUnit_iff_constantCoeff.2 (by simp_all)).dvd
          have z : d⁄dX ℚ 4 = 0 := derivative_C
          have d := congr(d⁄dX ℚ $a)
          have e := congr(d⁄dX ℚ $v)
          simp [derivative_pow, z] at d e
          have r k := congr(coeff (k+4) $(show d⁄dX ℚ V*(2*X-8*X^3-8*X^4) = V*(4-8*X^2-4*X^3) by linear_combination (4*V-2*X*d⁄dX ℚ V)*a-2*X*S*e-X*V*d+4*S*v))
          have g k := congr(coeff (k+3) $(show G*(2*X^3) = V*(1-2*X^2)-X^2 by linear_combination V*c+(2*X*G+1)*v))
          simp [pow_succ, mul_sub, ← mul_assoc, coeff_X, coeff_derivative, ← map_ofNat C] at r g
          clear d e
          grind
