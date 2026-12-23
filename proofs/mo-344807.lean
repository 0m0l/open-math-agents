import OMAStatements.S_mo_344807

theorem OMA.solution : type_of% @OMA.S_mo_344807.main := by
  refine ⟨?_, ?_⟩
  · intro k K V _ _ _ _ _ _ _ _ hadd hsemi
    refine ⟨{
      carrier := {v : V | ∀ σ : K ≃ₐ[k] K, σ • v = v}
      add_mem' := fun {u v} hu hv σ => by
        rw [hadd, hu σ, hv σ]
      zero_mem' := fun σ => by
        have h := hsemi σ 0 (0 : V)
        simpa [zero_smul] using h
      smul_mem' := fun c {v} hv σ => by
        rw [← algebraMap_smul K c v, hsemi, AlgEquiv.commutes, hv σ]
    }, fun _ => Iff.rfl⟩
  · intro k K V W _ _ _ _ _ _ _ _ _ f heq v hv σ
    rw [← heq σ v, hv σ]
