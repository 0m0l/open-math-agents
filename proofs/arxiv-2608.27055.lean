import OMAStatements.S_arxiv_2608_27055
import Mathlib

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_27055.main := by
  intro E _ _ P Q hP hQ hPP hQQ hPQ hQP x y
  simp only [← real_inner_self_eq_norm_sq, LinearMap.sub_apply, inner_sub_left, inner_sub_right, hP, hQ, hPP, hQQ, hPQ, hQP]
  rw [← real_inner_comm y (P x), ← real_inner_comm y (Q x), hP, hQ]
  ring
