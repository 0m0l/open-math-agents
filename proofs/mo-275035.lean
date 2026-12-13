import OMAStatements.S_mo_275035

open OMA.S_mo_275035

theorem OMA.solution : type_of% @OMA.S_mo_275035.main := by
  intro i j k l p q
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases p <;> fin_cases q <;>
    simp [Fin.sum_univ_three, leviCivita, pauli, kronecker] <;> ring
