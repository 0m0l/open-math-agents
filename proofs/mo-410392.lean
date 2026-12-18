import OMAStatements.S_mo_410392
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_410392.main := by
  refine ⟨![(0,0),(1,0),(0,1),(1,1)], ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> norm_num
  · intro k l hkl
    rw [Real.one_le_sqrt]
    fin_cases k <;> fin_cases l <;> simp_all <;> norm_num
  · have h1 := Real.pi_gt_three
    have : (1 + 4 * 1) / (Real.pi * 1 ^ 2) < 2 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    have : Int.floor ((1 + 4 * 1) / (Real.pi * 1 ^ 2)) < 2 := by
      rw [Int.floor_lt]; exact_mod_cast this
    omega
