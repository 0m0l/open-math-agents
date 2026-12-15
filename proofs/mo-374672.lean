import OMAStatements.S_mo_374672
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374672.main) := by
  rintro ⟨F, -, -, hF0, hF⟩
  have h0 := hF0 1
  have hpos : (0:ℝ) < F 1 + 2 := by linarith
  have := hF 1 (1 / (F 1 + 2)) 1 one_pos (by positivity) zero_le_one (by
    rw [abs_le]; constructor
    · have : 0 < 1 / (F 1 + 2) := by positivity
      linarith
    · have : 1 / (F 1 + 2) ≤ 1 := by rw [div_le_one hpos]; linarith
      linarith)
  have e : 1 / ((1:ℝ) ^ 2 * (1 / (F 1 + 2))) - 1 / 1 ^ 2 = F 1 + 1 := by
    field_simp; ring
  rw [e, abs_of_pos (by linarith)] at this
  norm_num at this
