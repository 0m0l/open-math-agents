import OMAStatements.S_mo_334520
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334520.main) := by
  intro h
  obtain ⟨C, δ, hC, hd, -, hb⟩ := h 1 one_pos (fun _ => 1) contDiff_const ⟨1/2, by norm_num, by norm_num, by simp⟩
  obtain ⟨e, he, h2, h1⟩ : ∃ e, 0 < e ∧ e < δ ∧ C * e ≤ 1/2 := ⟨min (δ/2) (1/(2*C)), by positivity,
    (min_le_left _ _).trans_lt (half_lt_self hd), by rw [mul_min_of_nonneg _ _ hC.le]; exact min_le_of_right_le (by field_simp; rfl)⟩
  have := abs_le.1 (hb e ⟨he, h2⟩)
  simp [intervalIntegral.integral_comp_sub_left (fun x => x)] at this
  nlinarith [Real.pi_gt_three, mul_le_mul_of_nonneg_right h1 (sq_nonneg e)]
