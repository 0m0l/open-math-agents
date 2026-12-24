import OMAStatements.S_arxiv_2402_05108
import Mathlib


open OMA.S_arxiv_2402_05108 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2402_05108.main := by
  intro τ τhat _ _
  constructor
  · constructor
    · rintro ⟨s, hs⟩
      have h := congrArg Matrix.det hs
      simp only [rankThreeProduct, Matrix.det_mul, Matrix.det_fin_three] at h
      simpa using h
    · rintro rfl
      refine ⟨![0, -1, 0, -1, 1, 0, 1, 0, 1, -1], ?_⟩
      simp only [rankThreeProduct, Matrix.mul_fin_three, Matrix.one_fin_three]
      simp [Matrix.cons_val]
  · constructor
    · rintro ⟨t, ht⟩
      have h := congrArg Matrix.det ht
      simp only [rankTwoProduct, Matrix.det_mul, Matrix.det_fin_two_of] at h
      simpa using h
    · rintro rfl
      refine ⟨![-1, -1, 1, -2, 0], ?_⟩
      simp only [rankTwoProduct, Matrix.mul_fin_two, Matrix.one_fin_two]
      simp [Matrix.cons_val]
      try norm_num
