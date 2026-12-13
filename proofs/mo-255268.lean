import OMAStatements.S_mo_255268
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_255268.main := by
  have hI : (∫ t in (0 : ℝ)..(2 * Real.pi), (Real.cos t) ^ 4) = 3 * Real.pi / 4 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, integral_cos_pow, integral_cos_sq]
    simp
    ring
  refine ⟨hI, fun C hC => ?_⟩
  rw [hI] at hC
  nlinarith [Real.pi_pos]
