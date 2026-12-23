import OMAStatements.S_mo_265408
import Mathlib

/-- Define bracket and anchor pointwise; every structure law holds coordinatewise by the corresponding law of L. -/
theorem OMA.solution : type_of% @OMA.S_mo_265408.main := by
  intro R A I _ _ _ L
  refine ⟨{ bracket := fun X Y t => L.bracket (X t) (Y t)
            anchor := fun X f t => L.anchor (X t) (f t)
            bracket_add_left := fun X Y Z => funext fun t => L.bracket_add_left _ _ _
            bracket_add_right := fun X Y Z => funext fun t => L.bracket_add_right _ _ _
            bracket_self := fun X => funext fun t => L.bracket_self _
            jacobi := fun X Y Z => funext fun t => L.jacobi _ _ _
            anchor_add_left := fun X Y r => funext fun t => L.anchor_add_left _ _ _
            anchor_smul_left := fun r s X => funext fun t => L.anchor_smul_left _ _ _
            anchor_add_right := fun X r s => funext fun t => L.anchor_add_right _ _ _
            anchor_mul_right := fun X r s => funext fun t => L.anchor_mul_right _ _ _
            leibniz := fun X Y r => funext fun t => L.leibniz _ _ _
            anchor_bracket := fun X Y r => funext fun t => L.anchor_bracket _ _ _ },
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩
