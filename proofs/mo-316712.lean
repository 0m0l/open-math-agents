import OMAStatements.S_mo_316712
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316712.main := by
  intro R l θ
  have hI : ∫ y in (0:ℝ)..1, Real.exp (2*R*y) * (R*(1+l*y)^2 + l*(1+l*y)) =
      (Real.exp (2*R)*(1+l)^2 - 1)/2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => Real.exp (2*R*y)*(1+l*y)^2/2)]
    · simp; ring
    · intro y _
      have h1 := ((hasDerivAt_id' y).const_mul (2*R)).exp
      have h2 := (((hasDerivAt_id' y).const_mul l).const_add 1).pow 2
      have h3 := (h1.mul h2).div_const 2
      exact h3.congr_deriv (by simp only [Pi.pow_apply]; push_cast; ring)
    · apply Continuous.intervalIntegrable
      fun_prop
  simp only [hI]
  refine ⟨by ring, ?_⟩
  constructor
  · intro h
    have : θ * (Real.exp (2*R)*(1+l)^2 - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · simp [h]
    · rw [h]; ring
