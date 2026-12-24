import OMAStatements.S_mo_134711
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_134711.main) := by
  intro h
  obtain ⟨a, _⟩ := h Empty (⊥ : SimpleGraph Empty) 
    ⟨fun e => e.elim, fun a => a.elim, fun u => u.elim, fun u => u.elim⟩
    (fun v => v.elim)
    ⟨SimpleGraph.Coloring.mk (fun e => e.elim) (fun {u} => u.elim)⟩
    (fun S _ => Or.inr (by simp))
  exact a.elim
