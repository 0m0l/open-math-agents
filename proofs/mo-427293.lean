import OMAStatements.S_mo_427293
import Mathlib

/-!
The two-element Boolean algebra is a star-autonomous poset: the tensor is conjunction, the unit is
`true`, the internal hom is implication and the dualizing object is `false`, so the dual is
negation. The dual of the unit is `false`, which is not the unit. For `x = true` and `y = false`
the dual of the tensor is `true`, while the tensor of the duals is `false`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_427293.main := by
  refine ⟨Bool, inferInstance,
    { tensor := fun a b => a && b
      unit := true
      internalHom := fun b c => !b || c
      dualizing := false
      tensor_assoc := by decide
      tensor_comm := by decide
      unit_tensor := by decide
      tensor_mono := @fun a b c d => by
        revert a b c d
        decide
      closed := by decide
      double_dual := by decide }, by decide, true, false, by decide⟩
