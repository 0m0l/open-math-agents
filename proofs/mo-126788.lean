import OMAStatements.S_mo_126788
import Mathlib

namespace OMA.MO126788

open OMA.S_mo_126788

open OMA.S_mo_126788

theorem main' : 
    ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ι : Type) (g : ι → E →L[ℝ] F),
    (∀ x, ∃ C, ∀ i, ‖g i x‖ ≤ C) → ∃ C', ∀ i, ‖g i‖ ≤ C'
    := by
  intro E F _ _ _ _ _ ι g h
  exact banach_steinhaus h

end OMA.MO126788

theorem OMA.solution : type_of% @OMA.S_mo_126788.main := by
  exact OMA.MO126788.main'
