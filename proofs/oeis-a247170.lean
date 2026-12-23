import OMAStatements.S_oeis_a247170
open PowerSeries Derivation
theorem OMA.solution : type_of% @OMA.S_oeis_a247170.main := by
  intro S G f s g n i
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := map_natCast _ k
  have a := congr(d⁄dX ℚ $f)
  have b := congr(d⁄dX ℚ $g)
  have c := congr(d⁄dX ℚ $a)
  have e := congr(d⁄dX ℚ $b)
  simp [leibniz, leibniz_pow, z] at a b c e
  have h : (d⁄dX ℚ (d⁄dX ℚ G)*(2*X*S^2) + d⁄dX ℚ G*(7*X^4-16*X^3-2*X^2-5) + (2*G+3)*(4*X+3*X^2))*X^2*4 = 0 :=
    mul_left_cancel₀ (a := S^2) (by aesop) (by
      linear_combination 4*X^2*S^3*e + 2*X*S*(7*X^4-16*X^3-2*X^2-5-4*S^2-4*X*S*d⁄dX ℚ S)*b + 6*S*(X^4-8*X^3-4*X^2+3)*g - 2*X^3*S^2*(2*G+3)*c + X^2*((2*G+3)*(6*X*S*d⁄dX ℚ S+4*S^2+5*(1-2*X^2-4*X^3+X^4)) - 12*S*(X^2+1))*a + 4*X*((2*G+3)*(2*S^2-5*X^2*(X^2-3*X-1)) - 6*S)*f)
  have h := congr(coeff (n+1) ($h*(1+X)))
  obtain _|_|_|_|_|_|_|n := n <;>
  simp [f, pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at i h ⊢ <;>
  linarith
