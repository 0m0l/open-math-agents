import OMAStatements.S_mo_187176
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187176.main) := by
  intro h
  obtain ⟨A, tA, ⟨J, ⟨e⟩⟩, hA⟩ := h Empty ⟨Bool, inferInstance, ⟨Homeomorph.empty⟩⟩
  haveI : IsEmpty A := ⟨fun a => (e.symm (fun _ => a)).elim⟩
  exact hA ⟨Empty, inferInstance, Bool, inferInstance, ⟨Homeomorph.empty⟩⟩
