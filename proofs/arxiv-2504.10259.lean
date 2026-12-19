import OMAStatements.S_arxiv_2504_10259
import Mathlib

open OMA.S_arxiv_2504_10259 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_10259.main := by
  intro p f s
  funext x
  simp only [blur]
  rw [← MeasureTheory.integral_sub_right_eq_self (fun y => f (x - y) * p y) s]
  congr 1
  funext y
  congr 2
  abel
