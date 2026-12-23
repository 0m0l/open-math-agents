import OMAStatements.S_mo_483788
import Mathlib

-- Problem: mo-483788
-- Upstream: https://mathoverflow.net/questions/483788
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_483788

theorem OMA.solution : type_of% @OMA.S_mo_483788.main := by
  intro V _ _ E _
  refine ⟨?_, ?_, ?_, ?_, ⟨Equiv.refl _⟩⟩
  · refine ⟨Sum.elim (fun _ => false) (fun _ => true), ?_⟩
    rintro (u | u) (v | v) h
    · exact False.elim h
    · simp
    · simp
    · exact False.elim h
  · ext (u | u) (v | v) <;> rfl
  · intro u
    symm
    apply Finset.card_bij (fun v _ => Sum.inr v)
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    · exact fun _ _ _ _ h => Sum.inr.inj h
    · rintro (v | v) hv
      · exact False.elim (Finset.mem_filter.mp hv).2
      · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩
  · intro v
    symm
    apply Finset.card_bij (fun u _ => Sum.inl u)
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
    · exact fun _ _ _ _ h => Sum.inl.inj h
    · rintro (u | u) hu
      · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩
      · exact False.elim (Finset.mem_filter.mp hu).2
