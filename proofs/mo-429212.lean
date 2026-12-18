import OMAStatements.S_mo_429212
import Mathlib

-- Problem: mo-429212
-- Upstream: https://mathoverflow.net/questions/429212
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open unitInterval


theorem OMA.solution : type_of% @OMA.S_mo_429212.main := by
  intro B F _ _ p
  unfold OMA.S_mo_429212.IsHurewiczConnection OMA.S_mo_429212.Cocyl
  constructor
  · exact ⟨{
      toFun := fun x => (x.val.1, x.val.2.2)
      invFun := fun y => ⟨(y.1, y.1 0, y.2), rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl (Prod.ext x.property rfl))
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop
    }⟩
  · refine ⟨ContinuousMap.curry ⟨fun z => (z.1.val.1 z.2, z.1.val.2.2), by fun_prop⟩,
      ⟨fun _ _ => rfl, fun x => Prod.ext x.property rfl⟩, fun _ _ _ _ => rfl⟩
