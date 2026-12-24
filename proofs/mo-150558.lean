import OMAStatements.S_mo_150558
import Mathlib

namespace OMA.MO150558

open OMA.S_mo_150558

open OMA.S_mo_150558

theorem main' : 
    ∀ b : ℝ, ∫ x : ℝ, Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b)
    := by
  intro b
  exact integral_gaussian b

end OMA.MO150558

theorem OMA.solution : type_of% @OMA.S_mo_150558.main := by
  exact OMA.MO150558.main'
