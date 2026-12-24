import OMAStatements.S_mo_396983

open OMA.S_mo_396983 in
theorem OMA.solution : type_of% @OMA.S_mo_396983.main := by
  intro s x
  have hg : ∀ n i v, Nat.pair n (Nat.pair i v) ∈ graph s ↔ s n i = v := by
    intro n i v
    simp [graph, Nat.unpair_pair]
  simp only [denotes, hg]
  rw [(PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)).mem_closure_iff]
  constructor
  · intro h k
    obtain ⟨_, hy, n, rfl⟩ := h _ ⟨x, k, rfl⟩ (PiNat.self_mem_cylinder x k)
    exact ⟨n, fun i hi => (PiNat.mem_cylinder_iff.1 hy) i hi⟩
  · rintro h o ⟨z, k, rfl⟩ hx
    rw [PiNat.mem_cylinder_iff_eq] at hx
    rw [← hx]
    obtain ⟨n, hn⟩ := h k
    exact ⟨s n, PiNat.mem_cylinder_iff.2 hn, n, rfl⟩
