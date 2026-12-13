import OMAStatements.S_mo_344092
import Mathlib

/-! For `A = B = 1` the mixed coefficient is `2`, so the mixed discriminant is `1`, while the
hyperdeterminant is `2 ^ 2 - 4 = 0`. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344092.main) := by
  intro h
  have h1 := h 1 1
  unfold OMA.S_mo_344092.mixedDiscriminant OMA.S_mo_344092.hyperdeterminant
    OMA.S_mo_344092.mixedCoefficient at h1
  rw [Matrix.det_one] at h1
  norm_num [Matrix.one_apply] at h1
