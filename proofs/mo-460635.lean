import OMAStatements.S_mo_460635
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_460635

theorem OMA.solution : type_of% @OMA.S_mo_460635.main := by
  refine ⟨fun h => ?_, fun h => ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ ⟨hR⟩ ⟨hL⟩ => ⟨⟨hR.comp (Over.mapPullbackAdj _)⟩, ⟨hL.comp (Over.mapPullbackAdj _)⟩⟩⟩ <;>
    obtain ⟨L, k, -⟩ := h Unit Unit Unit empty (identity Unit)
  exacts [(k ()).1.1.elim, (k ()).1.2.elim]
