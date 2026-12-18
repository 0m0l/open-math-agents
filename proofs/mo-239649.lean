import OMAStatements.S_mo_239649
import Mathlib

open Complex

theorem OMA.solution : type_of% @OMA.S_mo_239649.main := by
  intro f g z hg
  have hg' : Complex.normSq g ≠ 0 := by
    simp_all
  have hdiv : f / g - z = (f - z * g) / g := by
    field_simp
  rw [hdiv, Complex.normSq_div, Complex.normSq_div]
  field_simp
  ring
