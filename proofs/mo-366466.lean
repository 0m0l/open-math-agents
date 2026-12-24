import OMAStatements.S_mo_366466
import Mathlib

/-!
Multiply a vector by the first coordinate of the left factor. The multiplication table
satisfies the identities in dimension two. The second basis vector annihilates everything
on its right, which prevents a right unit.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366466.main) := by
  intro h
  let c (i j k : Fin 2) : ℂ := if i = 0 ∧ j = k then 1 else 0
  obtain ⟨u, hu⟩ := h 2 c (by
    intro i j k p
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases p <;> norm_num [c, Fin.sum_univ_two]) (by
    intro k p
    fin_cases k <;> fin_cases p <;> norm_num [c, Fin.sum_univ_two]) (by
    intro a b i q
    fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases q <;> norm_num [c, Fin.sum_univ_two])
  have he := (hu 1 1).2
  norm_num [c, Fin.sum_univ_two] at he
