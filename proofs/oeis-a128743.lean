import OMAStatements.S_oeis_a128743
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a128743.main :=
  fun | S, G, a, b, c, m+2, _ => by
          have ⟨V, v⟩ : S ∣ X^2 := (isUnit_iff_constantCoeff.2 (by simp_all)).dvd
          have d := congr(d⁄dX ℚ $a)
          have e := congr(d⁄dX ℚ $v)
          simp [show d⁄dX ℚ 6 = 0 ∧ d⁄dX ℚ 5 = 0 by simp [← map_ofNat C]] at d e
          have r k := And.intro
            congr(coeff (k+3) $(show d⁄dX ℚ V*(2*X-12*X^2+10*X^3) = V*(4-18*X+10*X^2) by linear_combination (4*V-2*X*d⁄dX ℚ V)*a-2*X*S*e-X*V*d+4*S*v))
            congr(coeff (k+3) $(show G*(2*X^3) = V*(1-4*X+X^2)+X^3-X^2 by linear_combination V*c+(2*X*G+1-X)*v))
          simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_X, coeff_derivative, ← map_ofNat C] at r
          have A := r m
          have B := r (m+1)
          have C := r (m+2)
          clear * - A B C
          cases m <;> grind
