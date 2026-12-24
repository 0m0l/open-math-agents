import OMAStatements.S_mo_437651
import Mathlib.RingTheory.Adjoin.FG

theorem OMA.solution : type_of% @OMA.S_mo_437651.main := by
  intro R _
  refine ⟨fun s => is_noetherian_subring_closure _ s.finite_toSet,
    fun s₁ s₂ => (Subring.closure_union _ _).symm, ?_⟩
  apply top_unique
  intro x _
  exact (le_iSup (fun s : Finset R => Subring.closure (s : Set R)) {x})
    (Subring.subset_closure (by simp))
