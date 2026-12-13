import OMAStatements.S_mo_135036
import Mathlib

/-! Verify the arctangent counterexample in the registered statement of
MathOverflow 135036. The spatial slope reverses sign as time crosses one. -/

open Real

private theorem spatial (t x : ℝ) :
    deriv (fun y => 10 + (1-t)*arctan y) x = (1-t)*(1 / (1+x^2)) := by
  exact (((hasDerivAt_arctan x).const_mul (1-t)).const_add 10).deriv

private theorem spatial₂ (t x : ℝ) :
    deriv (deriv (fun y => 10 + (1-t)*arctan y)) x =
      (1-t)*(-(2*x)/(1+x^2)^2) := by
  rw [show deriv (fun y => 10 + (1-t)*arctan y) = fun y => (1-t)*(1/(1+y^2)) from
    funext (spatial t)]
  have h : HasDerivAt (fun y : ℝ => 1+y^2) (2*x) x := by
    simpa using (((hasDerivAt_id x).pow 2).const_add 1)
  have h' := (h.inv (by positivity)).const_mul (1-t)
  simpa [one_div, div_eq_mul_inv] using h'.deriv

theorem OMA.solution : type_of% @OMA.S_mo_135036.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x t ht hT
    have hd : 0 < 10 + (1-t)*arctan x := by
      have h₁ : |1-t| ≤ 2 := abs_le.mpr (by constructor <;> linarith)
      have h₂ : |arctan x| ≤ 2 := abs_le.mpr (by
        constructor <;> linarith [neg_pi_div_two_lt_arctan x, arctan_lt_pi_div_two x, pi_lt_four])
      have := neg_abs_le ((1-t)*arctan x)
      rw [abs_mul] at this
      linarith [mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]
    have time : deriv (fun s : ℝ => 10 + (1-s)*arctan x) t = -arctan x := by
      simpa using ((((hasDerivAt_id t).const_sub 1).mul_const (arctan x)).const_add 10).deriv
    rw [spatial₂, time, div_mul_cancel₀ _ hd.ne']
    ring
  · intro x y h
    simpa using arctan_strictMono.monotone h
  · intro _ _ _ x y h
    exact neg_le_neg (arctan_strictMono.monotone h)
  · intro h
    have h' := h (show (0:ℝ) ≤ 1 by norm_num)
    simp [arctan_one] at h'
    linarith [pi_pos]
