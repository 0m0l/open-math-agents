import OMAStatements.S_mo_504761
import Mathlib
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_504761.main := by
  refine ⟨fun p hp => by_contra fun hn => ?_, Complex.exp, Complex.differentiable_exp, by simp,
    fun m n z => by rw [add_assoc, Complex.exp_add, mul_comm]⟩
  have h := congrArg leadingCoeff (Polynomial.funext fun z => by simpa [eval_comp] using hp 1 0 z :
    p.comp (X + C 1) = C (Complex.exp 1) * p)
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [natDegree_X_add_C]; decide),
    leadingCoeff_X_add_C] at h
  have := congrArg norm ((mul_eq_right₀ (leadingCoeff_ne_zero.2 hn)).1 (by simpa using h.symm))
  simp [Complex.norm_exp] at this
