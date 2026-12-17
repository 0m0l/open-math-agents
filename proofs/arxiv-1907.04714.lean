import OMAStatements.S_arxiv_1907_04714
import Mathlib

open ContinuousLinearMap

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_04714.main := by
  intro E F _ _ _ _ _ _ a b ha hb hab
  have h : adjoint a = b := by
    ext x
    have hx : a (b x) = x := DFunLike.congr_fun hab x
    have h₁ : ‖adjoint a x‖ ≤ ‖x‖ := (le_opNorm _ _).trans (by simpa using mul_le_mul_of_nonneg_right ha (norm_nonneg x))
    have h₂ : ‖b x‖ ≤ ‖x‖ := (le_opNorm _ _).trans (by simpa using mul_le_mul_of_nonneg_right hb (norm_nonneg x))
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have he := @norm_sub_sq ℂ E _ _ _ (adjoint a x) (b x)
    rw [adjoint_inner_left, hx, inner_self_eq_norm_sq] at he
    nlinarith [sq_nonneg (‖adjoint a x - b x‖), norm_nonneg (adjoint a x), norm_nonneg (b x), sq_le_sq' (by linarith [norm_nonneg x, norm_nonneg (b x)] : -‖x‖ ≤ ‖b x‖) h₂, sq_le_sq' (by linarith [norm_nonneg x, norm_nonneg (adjoint a x)] : -‖x‖ ≤ ‖adjoint a x‖) h₁]
  have hh : adjoint b = a := by simp [← h]
  exact ⟨hh ▸ hab, hh.symm⟩
