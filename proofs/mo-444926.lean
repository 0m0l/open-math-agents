import OMAStatements.S_mo_444926
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_444926.main := by
  intro alpha ha m n p q h
  have hnq : (n : ℝ) ^ 2 = (q : ℝ) ^ 2 := by
    by_contra hne
    have hd : (n : ℝ) ^ 2 - (q : ℝ) ^ 2 ≠ 0 := sub_ne_zero.mpr hne
    apply ha
    refine ⟨((p : ℚ) ^ 2 - (m : ℚ) ^ 2) / ((n : ℚ) ^ 2 - (q : ℚ) ^ 2), ?_⟩
    push_cast
    field_simp
    linarith
  have hnq' : n ^ 2 = q ^ 2 := by exact_mod_cast hnq
  have hn : n = q := Nat.pow_left_injective (by norm_num) hnq'
  subst hn
  have hmp : (m : ℝ) ^ 2 = (p : ℝ) ^ 2 := by linarith
  have hmp' : m ^ 2 = p ^ 2 := by exact_mod_cast hmp
  exact ⟨Nat.pow_left_injective (by norm_num) hmp', rfl⟩
