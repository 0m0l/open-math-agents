import OMAStatements.S_arxiv_2610_27814
import Mathlib

open OMA.S_arxiv_2610_27814

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_27814.main := by
  intro a b rL r rR z l k ha hb h1 h2 t
  simp only [companion, cubic]
  linear_combination
    (-t * (-k * t - l * t - 4 * r * t * a⁻¹ + 4 * r * t * b⁻¹ - 2 * r - 2 * rL * t * a⁻¹
      + 2 * rR * t * b⁻¹ + 4 * z) / 2) * h1 + (3 * t ^ 2 * (r + z)) * h2
