import OMAStatements.S_mo_222839
import Mathlib
-- Credit: @pankajarm
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_222839.main := by
  intro R M _ _ _ _ _ x hx
  apply le_antisymm le_top
  have hfg : (⊤ : Submodule R M).FG := Module.Finite.fg_top
  refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg ?_ ?_ (I := IsLocalRing.maximalIdeal R)
  · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  · rw [hx]
