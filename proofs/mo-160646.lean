import OMAStatements.S_mo_160646
import Mathlib
-- Credit: @pankajarm
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160646.main) := by
  rintro ⟨g, hg⟩
  have hs : Real.sqrt 3 < 2 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs1 : 1 < Real.sqrt 3 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set w : ℂ := ((Real.sqrt 3 - 2 : ℝ) : ℂ) with hw
  have hw1 : ‖w‖ < 1 := by
    rw [hw, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  have h0 := hg 0 (by simp)
  have h1 := hg w hw1
  have hval : OMA.S_mo_160646.liNegThree w = OMA.S_mo_160646.liNegThree 0 := by
    unfold OMA.S_mo_160646.liNegThree
    have : (1 + 4 * w + w ^ 2) = 0 := by
      rw [hw]; push_cast
      have : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast h3
      linear_combination this
    rw [this]; simp
  rw [hval, h0] at h1
  have : (Real.sqrt 3 - 2 : ℝ) = 0 := by rw [hw] at h1; exact_mod_cast h1.symm
  linarith
