import OMAStatements.S_mo_370392
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370392.main := by
  intro L hL
  have hm : ∀ n : ℕ, OMA.S_mo_370392.moment L n =
      (1 - (-1 : ℝ) ^ (n + 1)) * L ^ n / (2 * ((n : ℝ) + 1)) := by
    intro n
    unfold OMA.S_mo_370392.moment
    rw [integral_pow]
    have : (-L) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) * L ^ (n + 1) := by rw [← mul_pow]; ring
    rw [this]
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨hm, ?_, ?_, ?_⟩
  · rw [hm]; norm_num
  · rw [hm, hm]; norm_num; ring
  · rw [hm, hm]; norm_num
    intro h
    have : L ^ 4 = 0 := by nlinarith [h]
    exact (pow_pos hL 4).ne' this
