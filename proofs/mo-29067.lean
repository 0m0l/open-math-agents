import OMAStatements.S_mo_29067
import Mathlib

-- Problem: Is there a continuous bijection from a densely ordered space onto a discrete space?
-- Upstream: formal-conjectures statements/mo-29067.lean:0 (declaration OMA.S_mo_29067.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_29067.main := by
  intro X _ _ _ _ f hf hsurj hinj
  haveI hdisc : DiscreteTopology X := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hfib : ({x} : Set X) = f ⁻¹' {f x} := by
      ext y
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h => by rw [h], fun h => hinj h⟩
    rw [hfib]
    exact hf.isOpen_preimage _ (isOpen_discrete _)
  haveI hsub : Subsingleton X := DenselyOrdered.subsingleton_of_discreteTopology
  haveI hsubN : Subsingleton ℕ := hsurj.subsingleton
  exact absurd (Subsingleton.elim (0 : ℕ) 1) (by norm_num)
