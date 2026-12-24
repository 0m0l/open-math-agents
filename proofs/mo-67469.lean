import OMAStatements.S_mo_67469
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_67469.main := by
  intro G _ S
  have h1 : Subgroup.centralizer (Subgroup.closure S : Set G) = Subgroup.centralizer S :=
    Subgroup.centralizer_closure S
  refine ⟨h1, ?_⟩
  rw [h1]
  ext g
  simp only [Subgroup.mem_iInf, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
