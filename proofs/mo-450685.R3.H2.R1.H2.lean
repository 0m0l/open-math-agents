import OMAReductions.R_mo_450685_R3_H2_R1

/-!
Compare the extreme ratio with the square of the smaller adjacent
ratio. The last product in the identity also works in descending order.
-/

private lemma compose_gap (x y z t : ℤ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ht : 0 ≤ t)
    (gap : t*x*y < (x-y)^2)
    (sgn : 0 ≤ (x*z-y^2)*(y^2*z-x^3)) :
    t*(t+4)*x*z < (x-z)^2 := by
  have p : 0 < (x^2+y^2)^2 - ((t+2)*x*y)^2 := by
    have low : (t+2)*x*y < x^2+y^2 := by linarith
    have hi : 0 < x^2+y^2+(t+2)*x*y := by positivity
    linarith only [mul_pos (sub_pos.mpr low) hi]
  have h : 0 < x*y^2*((x-z)^2-t*(t+4)*x*z) := by
    have e : x*y^2*((x-z)^2-t*(t+4)*x*z) =
        z*((x^2+y^2)^2-((t+2)*x*y)^2)+(x*z-y^2)*(y^2*z-x^3) := by ring
    rw [e]
    exact add_pos_of_pos_of_nonneg (mul_pos hz p) sgn
  exact sub_pos.mp (pos_of_mul_pos_right h (by positivity))

theorem OMA.solution : OMA.R_mo_450685_R3_H2_R1.H2 := by
  intro x y z t hx xy yz ht f g
  have hy := hx.trans xy
  have hz := hy.trans yz
  rcases le_total (y^2) (x*z) with h|h
  · apply compose_gap x y z t hx hy hz ht f
    have q : x^3 ≤ y^2*z := by
      exact (pow_succ x 2).le.trans (mul_le_mul (pow_le_pow_left₀ hx.le xy.le 2)
        (xy.trans yz).le hx.le (sq_nonneg _))
    exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr q)
  · have q : y^2*x ≤ z^3 := by
      exact (mul_le_mul (pow_le_pow_left₀ hy.le yz.le 2) (xy.trans yz).le hx.le
        (sq_nonneg _)).trans (pow_succ z 2).ge
    have s : 0 ≤ (z*x-y^2)*(y^2*x-z^3) :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ((mul_comm z x).le.trans h))
        (sub_nonpos.mpr q)
    have e := compose_gap z y x t hz hy hx ht (by linarith) s
    linarith only [e]
