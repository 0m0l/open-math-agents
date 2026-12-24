import OMAStatements.S_mo_506146
import Mathlib
open OMA.S_mo_506146

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506146.main) := by
  intro h
  have n : ∀ k, ‖![1, -1, Complex.I] k‖ = 1 := by simp [Fin.forall_fin_succ]
  obtain ⟨N, D, hu, hi⟩ := h 1 1 one_pos _ (fun i j _ => by fin_cases i <;> fin_cases j <;> norm_num [Complex.ext_iff] at *) n ![1, 1, -1] (by simp [Fin.forall_fin_succ, Matrix.mem_unitaryGroup_iff])
  have e k : ev N (![1, -1, Complex.I] k) = ![1, 1, -1] k * ev D (![1, -1, Complex.I] k) := by
    rw [← hi k, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hu _ (n k)).1, Matrix.mul_one]
  have a := congrFun₂ (e 0) 0 0; have b := congrFun₂ (e 1) 0 0; have c := congrFun₂ (e 2) 0 0
  have := (hu _ (n 2)).1
  simp [ev, Fin.sum_univ_two, Matrix.det_unique] at a b c this
  exact this (by linear_combination c / 2 - (a + b) / 4 + Complex.I * (a - b) / 4)
