import OMAStatements.S_mo_26250
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_26250.main := by
  intro G A _ _ a t φ h
  have h1 : a ^ 2 = (t * a * t⁻¹)⁻¹ * a := by
    rw [h, inv_inv, sq]
  refine ⟨h1, ?_⟩
  rw [h1, map_mul, map_inv, map_mul, map_mul, map_inv]
  rw [mul_comm (φ t) (φ a), mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel]
