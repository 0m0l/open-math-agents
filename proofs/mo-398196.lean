import OMAStatements.S_mo_398196

open OMA.S_mo_398196
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_398196.main := by
  refine ⟨0, 0, rfl, contDiff_const, contDiff_const, ?_, ?_, ?_, ?_, ?_⟩
  · funext x
    ext v
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  · funext x
    ext v
    simp [extDeriv, pull, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  · funext x
    ext v
    simp [pull]
  · intro g v _ h₁ h₂
    exact Prod.ext h₁ h₂
  · intro h
    have hv := h (0, 0) (1, 0) (by intro u; simp)
    exact one_ne_zero (congrArg Prod.fst hv)
