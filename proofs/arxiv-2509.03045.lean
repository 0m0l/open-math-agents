import OMAStatements.S_arxiv_2509_03045
import Mathlib

open scoped RealInnerProductSpace
open OMA.S_arxiv_2509_03045

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03045.main := by
  intro d hd p q x y hp hq hpx hqy
  have h1 : ⟪x, transport q p y⟫ = ⟪transport p q x, y⟫ := by
    simp only [transport, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [real_inner_comm p q, real_inner_comm q x]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, norm_sub_sq_real, real_inner_comm (transport p q x) y]
  ring
