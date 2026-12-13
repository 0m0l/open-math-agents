import OMAStatements.S_arxiv_2610_27814
import Mathlib

open OMA.S_arxiv_2610_27814 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_27814.main := by
  intro a b rL r rR z l k ha hb h1 h2 t
  unfold companion cubic
  linear_combination (norm := (field_simp; ring)) (3 * t ^ 2 * (r + z)) * h2 + (-t*(-a*b*k*t - a*b*l*t - 2*a*b*r + 4*a*b*z + 4*a*r*t + 2*a*rR*t - 4*b*r*t - 2*b*rL*t)/(2*a*b)) * h1
