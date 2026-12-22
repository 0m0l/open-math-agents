import OMAStatements.S_mo_476639
import Mathlib
open OMA.S_mo_476639

theorem OMA.solution : type_of% @OMA.S_mo_476639.main := by
  refine ⟨fun ξ h => ?_, ⟨1, one_pos, fun ξ => by simp [principalSymbol]⟩, fun x y => 0, fun x y => 1 - x ^ 2 - y ^ 2, by fun_prop, by fun_prop, by norm_num, fun x y _ => by simp [L], fun x y _ => ?_, fun x y h => ⟨rfl, by linarith⟩⟩
  · contrapose! h
    simp only [principalSymbol] at h
    ext <;> simp <;> nlinarith [sq_nonneg ξ.1, sq_nonneg ξ.2]
  simp [L]
  ring
