import OMAReductions.R_mo_460862_R1
import Mathlib

open OMA.S_mo_460862

-- Credit: @jeonbik

theorem OMA.solution : OMA.R_mo_460862_R1.H1 := by
  intro A B hA hB
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  intro n hn1 hnle M hdet hcount hentry
  have hn : n = 1 := by omega
  subst n
  refine ⟨[], ?_, ?_, ?_⟩
  · simp
  · simp
  · rw [List.map_nil, List.prod_nil]
    ext i j
    fin_cases i
    fin_cases j
    rw [Matrix.det_fin_one] at hdet
    simpa using hdet
