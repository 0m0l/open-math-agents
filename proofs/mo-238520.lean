import OMAStatements.S_mo_238520
import Mathlib

open OMA.S_mo_238520


theorem OMA.solution : type_of% @OMA.S_mo_238520.main := by
  intro R k φ x hd
  have hv : ∀ u w : ℝ, deriv (fun v => L R k u v) w = 6*w := by
    intro u w
    have := (((hasDerivAt_pow 2 w).const_mul 3).add_const ((R/2)*u^2)).sub_const ((k/4)*u^4)
    unfold L
    rw [this.deriv]
    norm_num <;> ring
  have hu : ∀ u : ℝ, deriv (fun u => L R k u (deriv φ x)) u = R*u - k*u^3 := by
    intro u
    have := (((hasDerivAt_const u (3*(deriv φ x)^2)).add ((hasDerivAt_pow 2 u).const_mul (R/2))).sub
      ((hasDerivAt_pow 4 u).const_mul (k/4)))
    unfold L
    exact this.deriv.trans (by norm_num <;> ring)
  simp_rw [hv]
  rw [deriv_const_mul 6 hd, hu]
  ring
