import OMAStatements.S_mo_143927
import Mathlib

open MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143927.main) := by
  intro h
  obtain ⟨a, ha⟩ := h 1 le_rfl (X 0 ^ 2) ⟨fun _ _ => 1, by simp [Fin.sum_univ_one, pow_two]⟩
  have he := congrArg (eval (fun _ : Fin 1 => (1 : ℤ))) ha
  simp [Fin.sum_univ_one] at he
  linarith [sq_nonneg (a 0)]
