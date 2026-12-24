import OMAStatements.S_mo_372284
open OMA.S_mo_372284

theorem OMA.solution : type_of% @OMA.S_mo_372284.main := by
  intro F G V _ _ _ _ ρ K D v hv hk line comm
  obtain ⟨c, hc⟩ := line (D v) (fun k h => by rw [← comm, hk k h])
  have mem : ∀ x, x ∈ cyclic ρ x := by
    intro x
    exact Submodule.subset_span ⟨1, by simp⟩
  have incl : ∀ (x : V) (a : F), cyclic ρ (a • x) ≤ cyclic ρ x := by
    intro x a
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    change ρ g (a • x) ∈ cyclic ρ x
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  have eig : ∀ x ∈ cyclic ρ v, D x = c • x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨g, rfl⟩ := h
      rw [comm, hc, map_smul]
    | zero => simp
    | add x y _ _ ex ey => rw [map_add, ex, ey, smul_add]
    | smul a x _ ex => rw [map_smul, ex, smul_comm]
  refine ⟨c, eig, ?_, ?_⟩
  · intro w hw fw
    obtain ⟨a, ha⟩ := line w fw
    have na : a ≠ 0 := by rintro rfl; simp [ha] at hw
    have eq : cyclic ρ w = cyclic ρ v := by
      apply le_antisymm
      · rw [ha]; exact incl v a
      · have h := incl w a⁻¹
        rwa [show a⁻¹ • w = v by rw [ha, inv_smul_smul₀ na]] at h
    refine ⟨eq, fun b => ?_⟩
    rw [eig w (eq ▸ mem w : w ∈ cyclic ρ v)]
    exact ⟨fun e => (smul_left_injective F hw e.symm), fun e => by rw [e]⟩
  · intro hs
    apply hs
    · intro g x hx
      induction hx using Submodule.span_induction with
      | mem x h =>
        obtain ⟨k, rfl⟩ := h
        exact Submodule.subset_span ⟨g * k, by change ρ (g * k) v = ρ g (ρ k v); rw [map_mul]; rfl⟩
      | zero => simp
      | add x y _ _ ex ey => rw [map_add]; exact Submodule.add_mem _ ex ey
      | smul a x _ ex => rw [map_smul]; exact Submodule.smul_mem _ _ ex
    · intro h
      have z := mem v
      rw [h] at z
      exact hv z
