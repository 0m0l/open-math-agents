import OMAStatements.S_arxiv_2610_41141
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_41141.main := by
  intro X H _ _ _ _ flow koopman acts t x
  apply ext_inner_right ℝ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left, RKHS.kerFun_inner, RKHS.kerFun_inner, acts]
