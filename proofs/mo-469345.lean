import OMAStatements.S_mo_469345
import Mathlib
-- Credit: @pankajarm

/-- The shearing equivalence. -/
def OMA.shear469345 (G : Type) [CommGroup G] : G × G ≃* G × G where
  toFun x := (x.1, x.1⁻¹ * x.2)
  invFun x := (x.1, x.1 * x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by
    ext
    · rfl
    · simp only [Prod.snd_mul, Prod.fst_mul, mul_inv]
      rw [mul_mul_mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_469345.main := by
  intro G _ H
  refine ⟨OMA.shear469345 G, fun g g' => rfl, fun h g g' => ?_⟩
  show ((h : G) * g, ((h : G) * g)⁻¹ * ((h : G) * g')) = ((h : G) * g, g⁻¹ * g')
  congr 1
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
