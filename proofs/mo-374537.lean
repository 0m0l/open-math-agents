import OMAStatements.S_mo_374537
import Mathlib

open OMA.S_mo_374537

private def b (i : Fin 2) : ZMod 2 := i.val

private def a : Fin 2 ↪ Fin 2 ⊕ Fin 2 :=
  ⟨fun i => if i = 0 then Sum.inl 0 else Sum.inr 0, by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩

theorem OMA.solution : type_of% @OMA.S_mo_374537.main := by
  intro h
  have c : (Matrix.vandermonde b).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    decide +kernel
  have d : ((encoder 2 b).submatrix a id).det = 0 := by
    rw [Matrix.det_fin_two]
    decide +kernel
  exact h 2 b c a d
