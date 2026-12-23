import OMAStatements.S_arxiv_2504_13783

open OMA.S_arxiv_2504_13783
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_13783.main := by
  constructor
  · intro x y z
    funext i
    fin_cases i <;>
      simp [restrictedPolynomials, coefficientRows, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
      ring
  · have h : coefficientRows.det ≠ 0 := by
      norm_num [coefficientRows, Matrix.det_fin_three] <;> push_cast <;> norm_num
    exact?
