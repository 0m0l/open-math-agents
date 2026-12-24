import OMAStatements.S_mo_331556
import Mathlib.Analysis.Calculus.Deriv.Mul

theorem OMA.solution : type_of% @OMA.S_mo_331556.main := by
  intro E _ _ _ A B h
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp
  · intro t x
    simpa using (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t x)
  · intro s t x
    have hc : Commute A B := h
    exact DFunLike.congr_fun (((hc.smul_left t).smul_right s).exp_left.exp_right.eq) x
