import OMAStatements.S_mo_386795
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_386795.main := by
  intro X _
  rw [TopologicalSpace.noetherianSpace_iff_opens]
  constructor
  · intro H P ι Q h
    exact (isCompact_iff_finite_subcover.mp (H P)) (fun i => (Q i : Set X))
      (fun i => (Q i).isOpen) h
  · intro H P
    rw [isCompact_iff_finite_subcover]
    intro ι U hU hcov
    exact H P ι (fun i => ⟨U i, hU i⟩) hcov
