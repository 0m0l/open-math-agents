import OMAStatements.S_mo_291016
import Mathlib

open OMA.S_mo_291016 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291016.main) := by
  intro h
  have h8 : Function.Injective (alpha 8) := h 8 (Or.inl (by decide))
  have hr : 0 < spinFreeRank 8 - koFreeRank 8 := by decide
  have hxy : ((0, fun _ => 1, 0) : SpinBordism 8) = 0 := h8 rfl
  have h1 : (1 : ℤ) = 0 := congrFun (congrArg (fun z : SpinBordism 8 => z.2.1) hxy) ⟨0, hr⟩
  exact one_ne_zero h1
