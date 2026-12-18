import OMAStatements.S_mo_294217
import Mathlib

open OMA.S_mo_294217 in
theorem OMA.solution : type_of% @OMA.S_mo_294217.main := by
  intro G _ A _ f ρ h
  refine ⟨
    { toFun := fun x => ⟨fun n => ⟨x.1.1 n, fun g => congrFun (x.2 g) n⟩,
          fun n => Subtype.ext (x.1.2 n)⟩
      invFun := fun y => ⟨⟨fun n => (y.1 n).1, fun n => congrArg Subtype.val (y.2 n)⟩,
          fun g => funext fun n => (y.1 n).2 g⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl
      map_add' := fun x y => rfl }, fun x n => rfl⟩
