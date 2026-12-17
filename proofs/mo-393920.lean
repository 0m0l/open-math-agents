import OMAStatements.S_mo_393920
import Mathlib

open OMA.S_mo_393920 in
theorem OMA.solution : type_of% @OMA.S_mo_393920.main := by
  refine ⟨?_, ?_⟩
  · intro G _ _ _ f
    apply ContinuousMap.continuous_of_continuous_uncurry
    show Continuous fun p : G × G => f (p.1⁻¹ * p.2)
    fun_prop
  · intro G _ _ _ _
    apply ContinuousMap.continuous_of_continuous_uncurry
    show Continuous fun q : (G × C(G, ℂ)) × G => q.1.2 (q.1.1⁻¹ * q.2)
    first
      | fun_prop
      | exact continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
          (((continuous_fst.comp continuous_fst).inv).mul continuous_snd))
