import OMAStatements.S_mo_199464
import Mathlib

/-! Triangle inequality, the operator norm bound and the Hölder bound `‖b • u‖ ≤ ‖b‖ * ‖u‖` for the
action of bounded functions. -/

theorem OMA.solution : type_of% @OMA.S_mo_199464.main := by
  intro p _ _ _ H b u
  have h1 : ‖H (b • u)‖ ≤ ‖H‖ * (‖b‖ * ‖u‖) :=
    (H.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (MeasureTheory.Lp.norm_smul_le b u) (norm_nonneg _))
  have h2 : ‖b • H u‖ ≤ ‖b‖ * (‖H‖ * ‖u‖) :=
    (MeasureTheory.Lp.norm_smul_le b (H u)).trans
      (mul_le_mul_of_nonneg_left (H.le_opNorm u) (norm_nonneg _))
  calc ‖H (b • u) - b • H u‖ ≤ ‖H (b • u)‖ + ‖b • H u‖ := norm_sub_le _ _
    _ ≤ ‖H‖ * (‖b‖ * ‖u‖) + ‖b‖ * (‖H‖ * ‖u‖) := add_le_add h1 h2
    _ = 2 * ‖H‖ * ‖b‖ * ‖u‖ := by ring
