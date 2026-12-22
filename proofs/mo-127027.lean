import OMAStatements.S_mo_127027
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_127027.main) := by
  intro h
  have := h {0} {0} ⟨Finset.univ, ⟨1, fun i _ => Finset.mem_univ i⟩, ⟨1, fun i _ => Finset.mem_univ i⟩, rfl⟩
    Finset.univ ⟨1, fun i _ => Finset.mem_univ i⟩ ⟨Equiv.swap 0 1, fun i _ => Finset.mem_univ i⟩
  revert this
  decide +kernel
