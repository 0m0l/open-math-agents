import OMAStatements.S_mo_151573
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_151573.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m ⟨h1, h2⟩ hm
    have e00 := congrFun (congrFun hm 0) 0
    have e01 := congrFun (congrFun hm 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01
    rw [← h2] at e00
    rw [← h1] at e01
    have hb : m 0 1 * (2 * m 0 0 - 1) = 0 := by linear_combination e01
    rcases mul_eq_zero.1 hb with hb | hb
    · rw [hb] at e00
      have ha : m 0 0 * (m 0 0 - 1) = 0 := by linear_combination e00
      rcases mul_eq_zero.1 ha with ha | ha
      · left; ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, ← h1, ← h2]
      · right; ext i j; fin_cases i <;> fin_cases j <;> simp [← h1, ← h2, hb] <;> omega
    · omega
  · rintro ⟨f, g, hf, hg, hfg, -⟩
    have e := congrFun (congrFun hfg 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e
    rw [hf 0 1, hg 1 0] at e
    have : 2 * (f 0 0 * g 0 0) = 1 := by linear_combination e
    omega
  · refine ⟨!![1, 0; 0, 0], !![0, 0; 0, 1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | decide
      | (intro h; have := h.1; simp at this)
