import OMAStatements.S_mo_486889
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_486889.main := by
  intro f hf a
  by_contra hfa
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = a - 1 / f a := ⟨_, rfl⟩
  have hGd : ∀ x, HasDerivAt (fun u => ∫ t in a..u, f t) (f x) x :=
    fun x => (hcont.integral_hasStrictDerivAt a x).hasDerivAt
  have hφd : ∀ x, HasDerivAt (fun y => f y * (y - c) - 1) (-(f x) * (f x * (x - c) - 1)) x := by
    intro x
    have h1 := ((hf x).mul ((hasDerivAt_id' x).sub_const c)).sub_const 1
    refine h1.congr_deriv ?_
    ring
  have hψd : ∀ x, HasDerivAt
      (fun y => (f y * (y - c) - 1) * Real.exp (∫ t in a..y, f t)) 0 x := by
    intro x
    have := (hφd x).mul ((hGd x).exp)
    refine this.congr_deriv ?_
    ring
  have hconst := is_const_of_deriv_eq_zero (fun x => (hψd x).differentiableAt)
    (fun x => (hψd x).deriv)
  have := hconst a c
  have e1 : f a * (a - c) - 1 = 0 := by
    rw [hc]; field_simp; ring
  rw [e1, sub_self, mul_zero, zero_mul] at this
  have := Real.exp_pos (∫ t in a..c, f t)
  nlinarith
