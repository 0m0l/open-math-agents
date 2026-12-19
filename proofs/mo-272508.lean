import OMAStatements.S_mo_272508
open OMA.S_mo_272508
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_272508.main := by
  intro N V _ μ T _ _ _ _ _ B g hBg hBound
  have hpoint (x : N) : ‖B x (g x) (g x)‖ ≤ ‖B x‖ * ‖g x‖ ^ 2 := by
    calc
      ‖B x (g x) (g x)‖ ≤ ‖B x (g x)‖ * ‖g x‖ :=
        (B x (g x)).le_opNorm (g x)
      _ ≤ (‖B x‖ * ‖g x‖) * ‖g x‖ :=
        mul_le_mul_of_nonneg_right ((B x).le_opNorm (g x)) (norm_nonneg _)
      _ = ‖B x‖ * ‖g x‖ ^ 2 := by rw [pow_two, mul_assoc]
  have hfirst : ‖∫ x, B x (g x) (g x) ∂μ‖ ≤ ∫ x, ‖B x‖ * ‖g x‖ ^ 2 ∂μ := by
    calc
      ‖∫ x, B x (g x) (g x) ∂μ‖ ≤ ∫ x, ‖B x (g x) (g x)‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖B x‖ * ‖g x‖ ^ 2 ∂μ := integral_mono hBg.norm hBound hpoint
  refine ⟨hfirst, ?_⟩
  intro C hC hg
  calc
    ‖∫ x, B x (g x) (g x) ∂μ‖ ≤ ∫ x, ‖B x‖ * ‖g x‖ ^ 2 ∂μ := hfirst
    _ ≤ ∫ x, C * ‖g x‖ ^ 2 ∂μ :=
      integral_mono hBound (hg.const_mul C) fun x =>
        mul_le_mul_of_nonneg_right (hC x) (sq_nonneg _)
    _ = C * ∫ x, ‖g x‖ ^ 2 ∂μ := integral_const_mul _ _
