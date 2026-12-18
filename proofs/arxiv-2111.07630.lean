import OMAStatements.S_arxiv_2111_07630
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_07630.main := by
  intro u a b hu hb
  simp only [dotProduct, Fin.sum_univ_three] at hu hb
  simp [dotProduct, Fin.sum_univ_three, cross_apply]
  constructor
  · first
    | linear_combination (-(b 0 * b 0 + b 1 * b 1 + b 2 * b 2)) * hu + (u 0 * b 0 + u 1 * b 1 + u 2 * b 2) * hb
    | linear_combination (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) * hu - (u 0 * b 0 + u 1 * b 1 + u 2 * b 2) * hb
  · first
    | linear_combination (-(b 0 * b 0 + b 1 * b 1 + b 2 * b 2)) * hu + (u 0 * b 0 + u 1 * b 1 + u 2 * b 2) * hb
    | linear_combination (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) * hu - (u 0 * b 0 + u 1 * b 1 + u 2 * b 2) * hb
