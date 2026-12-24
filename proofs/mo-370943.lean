import OMAStatements.S_mo_370943

/-!
Source: https://mathoverflow.net/questions/370943
Credit: @Kay0k1

Local radial complex Monge-Ampere model for a Kummer resolution, not a compact K3 metric. For radial derivative u with u squared equal to 1+c/r squared and differentiated relation for v, prove determinant one and positivity of the Hermitian Hessian in real radial coordinates.
-/

theorem OMA.solution : type_of% @OMA.S_mo_370943.main := by
  intro x y u v c r hr hu h k
  have e : u^2 + u*v*r = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hr.ne')
    nlinarith only [h,k]
  constructor
  · unfold r at e
    linarith only [e]
  intro a b hab
  have hp : 0 < u + v*r := pos_of_mul_pos_right (show 0 < u*(u+v*r) by nlinarith) hu.le
  have hs : 0 < (x*a+y*b)^2 + (x*b-y*a)^2 := by
    unfold r at hr
    nlinarith only [mul_pos hr hab]
  apply pos_of_mul_pos_right _ hr.le
  have ht : 0 < (u+v*r)*(x*a+y*b)^2 + u*(x*b-y*a)^2 := by
    rcases lt_or_eq_of_le (sq_nonneg (x*a+y*b)) with h1|h1
    · exact add_pos_of_pos_of_nonneg (mul_pos hp h1) (mul_nonneg hu.le (sq_nonneg _))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hp.le (sq_nonneg _)) (mul_pos hu (by linarith))
  unfold r at ht ⊢
  linarith only [ht]
