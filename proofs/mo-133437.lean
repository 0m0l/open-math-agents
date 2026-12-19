-- Upstream: statements/mo-133437.lean (declaration OMA.S_mo_133437.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_133437
import Mathlib

open OMA.S_mo_133437

theorem OMA.solution : type_of% @OMA.S_mo_133437.main := by
  intro ω ω' hω hω'
  have hfin : ∀ s : Set ℕ, s.Finite → s ∉ ω' := by
    intro s hs hmem
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ω'.empty_notMem hmem
    | @insert a s _ _ ih =>
      rw [Set.insert_eq] at hmem
      rcases (Ultrafilter.union_mem_iff).mp hmem with h | h
      · exact hω' a h
      · exact ih h
  refine ⟨ω.bind (fun k => ω'.map (Prod.mk k)), fun A => Iff.rfl, ?_⟩
  intro F hF hmem
  have : {k : ℕ | {n : ℕ | (k, n) ∈ F} ∈ ω'} ∈ ω := hmem
  have hempty : {k : ℕ | {n : ℕ | (k, n) ∈ F} ∈ ω'} = ∅ := by
    ext k
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    exact hfin _ ((hF.preimage (Prod.mk_right_injective k).injOn))
  rw [hempty] at this
  exact ω.empty_notMem this
