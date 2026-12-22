import OMAStatements.S_mo_272508
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_272508.main := by
  intro N V _ μ T _ _ _ _ _ B g hB hN
  have hpt : ∀ x, ‖B x (g x) (g x)‖ ≤ ‖B x‖ * ‖g x‖ ^ 2 := by
    intro x
    have := (B x).le_opNorm₂ (g x) (g x)
    rw [sq, ← mul_assoc]; exact this
  have h1 : ‖∫ x, B x (g x) (g x) ∂μ‖ ≤ ∫ x, ‖B x‖ * ‖g x‖ ^ 2 ∂μ :=
    MeasureTheory.norm_integral_le_of_norm_le hN (Filter.Eventually.of_forall hpt)
  refine ⟨h1, fun C hC hg => h1.trans ?_⟩
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_mono hN (hg.const_mul C)
  intro x
  exact mul_le_mul_of_nonneg_right (hC x) (by positivity)
