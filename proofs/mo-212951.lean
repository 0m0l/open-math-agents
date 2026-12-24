import OMAStatements.S_mo_212951
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_212951.main := by
  refine ⟨fun P => ?_⟩
  let _ := P
  have h : ((1 : Fin 2) ⟶ (0 : Fin 2)) := 0
  have h2 : (1 : Fin 2) ≤ 0 := h.down.down
  exact absurd h2 (by decide)
