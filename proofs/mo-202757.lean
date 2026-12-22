import OMAStatements.S_mo_202757
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_202757.main := by
  refine ⟨?_, ?_⟩
  · intro K _ h2 n A
    have key : (1 - (2 : K) • A) * (1 - (2 : K) • A) = 1 + (4 : K) • (A * A - A) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
      module
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    rw [key, add_eq_left, smul_eq_zero, sub_eq_zero]
    simp [h4]
  · refine ⟨!![0, 1; 0, 0], ?_, ?_⟩
    · decide
    · have : (2 : ZMod 2) = 0 := rfl
      rw [this, zero_smul, sub_zero, one_mul]
