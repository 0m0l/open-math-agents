import OMAStatements.S_arxiv_2007_02995
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_02995.main := by
  intro i
  rintro ⟨c, hc, hci, h⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [Finset.sum_apply, Fin.sum_univ_five, Pi.smul_apply, smul_eq_mul,
    OMA.S_arxiv_2007_02995.v] at h0 h1 h2 h3
  have := hc 0
  have := hc 1
  have := hc 2
  have := hc 3
  have := hc 4
  fin_cases i <;> simp at h0 h1 h2 h3 hci <;> linarith
