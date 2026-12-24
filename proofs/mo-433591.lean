import OMAStatements.S_mo_433591
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_433591.main := by
  intro n
  dsimp only
  refine ⟨(ZMod.natCast_self (n + 3)).symm, fun i => by push_cast; rfl, ?_⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨fun x : ZMod (n + 3) => ⟨x.val, ZMod.val_lt x⟩, ?_, ?_⟩
  · intro i
    ext
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
  · intro x
    exact ZMod.natCast_zmod_val x
