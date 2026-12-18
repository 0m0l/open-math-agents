import OMAStatements.S_mo_157448

open Subgroup

-- Term proof: each choice function w gives a subgroup with centralizer equal to the center,
-- and each such H contains the closure of a choice function built by choose from its elements.
theorem OMA.solution : type_of% @OMA.S_mo_157448.main := fun G _ =>
  le_antisymm (le_iInf fun w => iInf_le_of_le ⟨_, (center_le_centralizer _).antisymm' fun x h => of_not_not fun n => (w ⟨x, n⟩).2 fun _ e => by subst e; exact (h _ (subset_closure ⟨_, rfl⟩)).symm⟩ le_rfl)
    (le_iInf fun H => by
      choose y h n using fun x : {x // x ∉ center G} => not_forall₂.1 fun h => x.2 (H.2.le h)
      exact iInf_le_of_le (fun x => ⟨y x, fun e => n x (e _ rfl).symm⟩) ((closure_le _).2 fun _ ⟨x, e⟩ => e ▸ h x))
