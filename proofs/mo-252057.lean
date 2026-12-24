import OMAStatements.S_mo_252057
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_252057.main := by
  intro X T _ _
  refine ⟨{ toFun := fun Z t => {x | (x, t) ∈ Z}, invFun := fun g => {p | p.1 ∈ g p.2},
            left_inv := fun Z => rfl, right_inv := fun g => rfl }, ?_⟩
  intro U _ f Z u
  rfl
