import OMAStatements.S_mo_245146
import Mathlib

-- Problem: mo-245146
-- Upstream: https://mathoverflow.net/questions/245146
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_245146.main := by
  intro G R V _ _ _ _ _ _ _ _ ρ h1 hmul hcont L hL hLo
  obtain ⟨s, hs⟩ := hL
  classical
  set K : Set V := ⋃ x ∈ s, Set.range (fun g => ρ g x) with hK
  have hKc : IsCompact K := s.isCompact_biUnion (fun x _ => isCompact_range (hcont x))
  obtain ⟨t, htK, hcov⟩ := hKc.elim_nhds_subcover (fun y => {z : V | z - y ∈ L}) (by
    intro y _
    apply IsOpen.mem_nhds
    · exact hLo.preimage (continuous_id.sub continuous_const)
    · simp [L.zero_mem])
  have hKinv : ∀ g, ∀ z ∈ K, ρ g z ∈ K := by
    intro g z hz
    simp only [hK, Set.mem_iUnion, Set.mem_range] at hz ⊢
    obtain ⟨x, hx, h, rfl⟩ := hz
    exact ⟨x, hx, g * h, hmul g h x⟩
  set M : Submodule R V := L ⊔ Submodule.span R (t : Set V)
  have hKM : ∀ z ∈ K, z ∈ M := by
    intro z hz
    have := hcov hz
    simp only [Set.mem_iUnion, Set.mem_setOf_eq] at this
    obtain ⟨y, hy, hzy⟩ := this
    have : z = (z - y) + y := by abel
    rw [this]
    exact M.add_mem (Submodule.mem_sup_left hzy)
      (Submodule.mem_sup_right (Submodule.subset_span hy))
  have hsK : ∀ x ∈ s, x ∈ K := by
    intro x hx
    simp only [hK, Set.mem_iUnion, Set.mem_range]
    exact ⟨x, hx, 1, h1 x⟩
  have fwd : ∀ g, M ≤ M.comap (ρ g) := by
    intro g
    apply sup_le
    · rw [← hs, Submodule.span_le]
      intro x hx
      exact hKM _ (hKinv g x (hsK x hx))
    · rw [Submodule.span_le]
      intro y hy
      exact hKM _ (hKinv g y (htK y hy))
  refine ⟨M, le_sup_left, ?_, ?_, ?_⟩
  · exact Submodule.FG.sup ⟨s, hs⟩ ⟨t, rfl⟩
  · exact AddSubgroup.isOpen_mono (H₁ := L.toAddSubgroup) (H₂ := M.toAddSubgroup)
      (le_sup_left : L ≤ M) hLo
  · intro g x
    constructor
    · intro h
      have := fwd g⁻¹ h
      simp only [Submodule.mem_comap] at this
      rwa [← hmul, inv_mul_cancel, h1] at this
    · intro h
      exact fwd g h
