import OMAStatements.S_mo_488642
import Mathlib

open Complex

theorem OMA.solution : type_of% @OMA.S_mo_488642.main := by
  have hz := isPrimitiveRoot_exp 10 (by norm_num)
  have hp (t : ℝ) : cexp (I / 10 * ↑(t + 2 * Real.pi)) = cexp (2 * Real.pi * I / (10 : ℕ)) * cexp (I / 10 * t) := by
    rw [← exp_add]; push_cast; ring_nf
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => cexp (I / 10 * t)) (cexp (I / 10 * t) * (I / 10)) t := by
    simpa using ((ofRealCLM.hasDerivAt (x := t)).const_mul (I / 10)).cexp
  refine ⟨_, _, _, hz.pow_eq_one, fun h => absurd (hz.dvd_of_pow_eq_one 2 h) (by norm_num), by simp,
    fun t => ⟨hd t, ?_⟩, fun t => ⟨hp t, by rw [hp, mul_assoc]⟩⟩
  exact (hd t).mul_const (I / 10) |>.congr_deriv (by linear_combination (cexp (I / 10 * t) / 100) * Complex.I_mul_I)
