import OMAStatements.S_mo_310624
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_310624.main := by
  intro X Y Z _ _ _ B x₁ x₂ y₁ y₂
  simp only [map_add, AddMonoidHom.add_apply]
  abel
