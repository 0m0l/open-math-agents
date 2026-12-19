import OMAStatements.S_mo_242862
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_242862.main := by
  intro μ hμ h t
  calc
    _ = ∫ _ : Fin 3 → ℝ, (1 : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [h] with x hx
      simp [hx]
    _ = 1 := by simp
