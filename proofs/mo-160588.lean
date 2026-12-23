import OMAStatements.S_mo_160588
import Mathlib

namespace OMA.MO160588

open OMA.S_mo_160588

open OMA.S_mo_160588

theorem main' : 
    ∀ (E F G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) (x : E) (y : F), ‖B x y‖ ≤ ‖B‖ * ‖x‖ * ‖y‖
    := by
  intro E F G _ _ _ _ _ _ B x y
  exact B.le_opNorm₂ x y

end OMA.MO160588

theorem OMA.solution : type_of% @OMA.S_mo_160588.main := by
  exact OMA.MO160588.main'
