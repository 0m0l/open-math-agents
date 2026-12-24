import OMAStatements.S_mo_372284
import Mathlib
open OMA.S_mo_372284 in
theorem OMA.solution : type_of% @OMA.S_mo_372284.main := by
  intro F G V _ _ _ _ ρ K D v hv hK hline hD
  obtain ⟨c, hc⟩ := hline (D v) (fun k hk => by rw [← hD, hK k hk])
  have hcyc : ∀ x ∈ cyclic ρ v, D x = c • x := by
    intro x hx
    unfold cyclic at hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨g, rfl⟩ := h
      show D (ρ g v) = c • ρ g v
      rw [hD, hc, map_smul]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
    | smul a x _ hx => rw [map_smul, hx, smul_comm]
  have hmem : ∀ g, ρ g v ∈ cyclic ρ v := fun g => Submodule.subset_span ⟨g, rfl⟩
  have hvm : v ∈ cyclic ρ v := by simpa using hmem 1
  refine ⟨c, hcyc, ?_, ?_⟩
  · intro w hw hwK
    obtain ⟨a, rfl⟩ := hline w hwK
    have ha : a ≠ 0 := by
      rintro rfl
      exact hw (zero_smul F v)
    constructor
    · apply le_antisymm
      · apply Submodule.span_le.2
        rintro _ ⟨g, rfl⟩
        show ρ g (a • v) ∈ cyclic ρ v
        rw [map_smul]
        exact Submodule.smul_mem _ _ (hmem g)
      · apply Submodule.span_le.2
        rintro _ ⟨g, rfl⟩
        show ρ g v ∈ cyclic ρ (a • v)
        have h : ρ g (a • v) ∈ cyclic ρ (a • v) := Submodule.subset_span ⟨g, rfl⟩
        have h2 := Submodule.smul_mem _ a⁻¹ h
        rwa [map_smul, inv_smul_smul₀ ha] at h2
    · intro b
      rw [hcyc _ (Submodule.smul_mem _ a hvm)]
      constructor
      · intro h
        exact (smul_left_injective F hw h).symm
      · rintro rfl
        rfl
  · intro hs
    apply hs
    · intro g x hx
      unfold cyclic at hx
      induction hx using Submodule.span_induction with
      | mem x h =>
        obtain ⟨g', rfl⟩ := h
        show ρ g (ρ g' v) ∈ _
        have := hmem (g * g')
        rwa [map_mul] at this
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
    · intro h
      rw [h] at hvm
      exact hv ((Submodule.mem_bot F).1 hvm)
