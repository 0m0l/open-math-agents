import OMAStatements.S_mo_245146
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)
open Submodule Set

theorem OMA.solution : type_of% @OMA.S_mo_245146.main := by
  intro G R V _ _ _ _ _ _ _ _ ρ a b c L ⟨s, e⟩ o
  classical
  let K := ⋃ x ∈ s, range fun g => ρ g x
  have i g z (h : z ∈ K) : ρ g z ∈ K := by
    simp only [K, mem_iUnion₂] at *
    obtain ⟨x, j, k, rfl⟩ := h
    exact ⟨x, j, g * k, b ..⟩
  obtain ⟨t, u, v⟩ := (s.isCompact_biUnion fun x _ => isCompact_range (c x)).elim_nhds_subcover (fun y => {z | z - y ∈ L}) fun y _ => (o.preimage (continuous_sub_right y)).mem_nhds (by simp)
  have w z (h : z ∈ K) : z ∈ L ⊔ span R t :=
    let ⟨y, j, k⟩ := mem_iUnion₂.1 (v h)
    sub_add_cancel z y ▸ add_mem (mem_sup_left k) (mem_sup_right (subset_span j))
  have f g : L ⊔ span R t ≤ (L ⊔ span R t).comap (ρ g) := sup_le (e.ge.trans (span_le.2 fun x h => w _ (mem_iUnion₂.2 ⟨x, h, g, rfl⟩))) (span_le.2 fun y h => w _ (i _ _ (u y h)))
  exact ⟨_, le_sup_left, .sup ⟨s, e⟩ ⟨t, rfl⟩, AddSubgroup.isOpen_mono (H₁ := L.toAddSubgroup) (H₂ := (L ⊔ span R t).toAddSubgroup) (le_sup_left : L ≤ _) o, fun g x => ⟨fun h => by simpa [← b, a] using f g⁻¹ h, (f g ·)⟩⟩
