import OMAStatements.S_mo_144258
import Mathlib

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144258.main) := by
  intro h
  have := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries ℂ)).injective
  let X : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ) := !![2, 1; 1, 1]
  let Y : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ) := !![3, 1; 2, 1]
  let s : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (PowerSeries ℂ) := fromBlocks 0 1 1 0
  have hX : X.det = 1 := by simp [X, det_fin_two]; norm_num
  have hY : Y.det = 1 := by simp [Y, det_fin_two]; norm_num
  have rX : OMA.S_mo_144258.RS X := by simp [OMA.S_mo_144258.RS, hX, X, trace_fin_two]; norm_num
  have rY : OMA.S_mo_144258.RS Y := by simp [OMA.S_mo_144258.RS, hY, Y, trace_fin_two]; norm_num
  obtain ⟨P, -, hP, -, e, -⟩ := h ℂ X Y Y X hX hY hY hX rX rY rY rX
    ⟨s, s, by simp [s, fromBlocks_multiply, ← fromBlocks_one], by simp [s, fromBlocks_multiply, ← fromBlocks_one],
      by simp [s, fromBlocks_multiply]⟩
  have := congrArg (fun M => trace (M * P.adjugate)) e
  rw [trace_mul_cycle, adjugate_mul, mul_assoc, mul_adjugate, hP, one_smul, one_mul, mul_one] at this
  norm_num [X, Y, trace_fin_two] at this
