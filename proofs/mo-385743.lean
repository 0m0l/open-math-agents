import OMAStatements.S_mo_385743
import Mathlib

open DihedralGroup

private def scaleD (m : ZMod 0) : DihedralGroup 0 → DihedralGroup 0
  | r z => r (m * z)
  | sr z => sr (m * z)

private def scaleHom (m : ZMod 0) : DihedralGroup 0 →* DihedralGroup 0 where
  toFun := scaleD m
  map_one' := by change r (m * 0) = r 0; rw [mul_zero]
  map_mul' := by
    intro a b
    cases a <;> cases b <;> simp [scaleD, mul_add, mul_sub]

theorem OMA.solution : type_of% @OMA.S_mo_385743.main := by
  intro m hm
  refine ⟨scaleHom m, ?_, fun _ => rfl, fun _ => rfl⟩
  intro a b h
  change scaleD m a = scaleD m b at h
  cases a <;> cases b <;> simp_all [scaleD]
