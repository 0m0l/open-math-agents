import OMAStatements.S_mo_416877
import Mathlib
open OMA.S_mo_416877

theorem OMA.solution : type_of% @OMA.S_mo_416877.main := by
  intro h
  have te (e : Fin 2 ↪o Fin 2) : e 0 = 0 ∧ e 1 = 1 := by have := e.lt_iff_lt.2 (show (0 : Fin 2) < 1 by decide); omega
  have tc (M : Matrix (Fin 2) (Fin 2) ℚ) e f : compound 2 M e f = M.det := by simp [compound, Matrix.det_fin_two, te]
  let : Unique (Fin 2 ↪o Fin 2) := ⟨⟨.refl _⟩, fun e => by ext i; fin_cases i <;> simp [te]⟩
  have hm : (1 : AlgebraicClosure ℚ) ∈ poweredEigenvalues 2 (.diagonal ![1, 4]) := ⟨1, by simp [Matrix.charpoly_diagonal, Fin.prod_univ_two], one_pow 2⟩
  rw [h ℚ 2 2 two_pos le_rfl _ (.diagonal ![2, 2]) (by classical simp [compoundDet, Matrix.det_unique, tc]) (by ext; simp [tc]; norm_num)] at hm
  obtain ⟨z, hz, h1⟩ := hm
  simp [Matrix.charpoly_diagonal, Fin.prod_univ_two, sub_eq_zero] at hz
  subst hz
  norm_num at h1
