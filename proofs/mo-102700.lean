import OMAStatements.S_mo_102700
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_102700.main) := by
  intro h
  have hl : OMA.S_mo_102700.LocallyStrictlyContractible (ULift Empty) := by
    intro p
    exact (ULift.down p).elim
  obtain ⟨U, -, -, r, -, -⟩ := h (ULift Empty) hl PUnit (fun x => (ULift.down x).elim)
    (Topology.IsEmbedding.of_subsingleton _)
  exact (ULift.down (r PUnit.unit)).elim
