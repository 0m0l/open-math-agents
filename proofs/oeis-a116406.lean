import OMAStatements.S_oeis_a116406
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a116406.main := by
  intro S G s _ g n k
  have a := congr(d⁄dX ℚ $g)
  have b := congr(d⁄dX ℚ $a)
  have t := congr(d⁄dX ℚ $s)
  have r := congr(d⁄dX ℚ $t)
  simp [← map_ofNat (C (R := ℚ)), Derivation.leibniz, pow_succ] at a b t r
  simp only [map_ofNat] at *
  have c := congr(coeff (n-1) $((mul_eq_zero.1 (by
    linear_combination (1-4*X^2)*(2*X*(1-4*X^2)*b + 4*(4*X^2-X-1)*a
      + X*(1+X)*(S*r - d⁄dX ℚ S*t - 2*d⁄dX ℚ (d⁄dX ℚ S)*s))
      + 2*(2*X-1)*(2*(8*X^2-1)*g + (X^2+3*X+1)*(S*t - 2*d⁄dX ℚ S*s)) :
    (1-4*X^2)*(1+2*X)*(4*(X*(1-2*X)*(1-4*X^2)*d⁄dX ℚ (d⁄dX ℚ G)
      + (-2+2*X-4*X^2+16*X^3)*d⁄dX ℚ G + 2*G)) = 0)).resolve_left fun q => by simpa using congr(coeff 0 $q)))
  rcases n with _ | _ | _ | _ | _ | n <;>
  simp [← map_ofNat (C (R := ℚ)), mul_add, mul_sub, add_mul, sub_mul, mul_assoc, pow_succ, coeff_derivative] at k c ⊢ <;>
  linear_combination c/4
