import OMAStatements.S_mo_133561
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_133561.main := by
  intro ε hε h
  obtain ⟨recover, hrec⟩ := h (Fin 0) 0 0
  have := hrec (fun _ _ => 0) (Equiv.equivOfIsEmpty _ _) (fun _ _ => ⟨le_refl 0, rfl⟩)
    (fun i => i.elim0)
  simp at this
