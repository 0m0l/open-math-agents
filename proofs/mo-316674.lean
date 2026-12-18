import OMAStatements.S_mo_316674
import Mathlib

open OMA.S_mo_316674

theorem OMA.solution : type_of% @OMA.S_mo_316674.main := by
  intro p _ k _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l g h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rho, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro l
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rho]
  · intro l w _ hw
    obtain ⟨c, hc⟩ := hw (1, 0)
    have e0 := congrFun hc 0
    have e1 := congrFun hc 1
    simp [rho, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
    by_contra hne
    have hc1 : c = 1 := by
      have : (c - 1) * w 1 = 0 := by linear_combination -e1
      rcases mul_eq_zero.mp this with h | h
      · linear_combination h
      · exact absurd h hne
    rw [hc1] at e0
    exact hne (by linear_combination e0)
  · intro l m P hP h
    have a1 := h (1, 0)
    have a2 := h (0, 1)
    have e00 := congrFun (congrFun a1 0) 0
    have e01 := congrFun (congrFun a1 0) 1
    have f01 := congrFun (congrFun a2 0) 1
    simp [rho, Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 f01
    rw [Matrix.det_fin_two] at hP
    have hr : P 1 0 = 0 := e00
    have hs : P 0 0 = P 1 1 := by linear_combination e01
    have hp : P 0 0 ≠ 0 := by
      intro h0
      rw [hr, ← hs, h0] at hP
      simp at hP
    have : (l - m) * P 0 0 = 0 := by linear_combination f01 - m * hs
    rcases mul_eq_zero.mp this with h1 | h1
    · linear_combination h1
    · exact absurd h1 hp
