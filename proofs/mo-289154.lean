import OMAStatements.S_mo_289154

-- Graph = intersection over dual functionals of closed sets (SeparatingDual); converse via closed kernel.
theorem OMA.solution : type_of% @OMA.S_mo_289154.main := fun {𝕜} _ E => ⟨fun h F _ _ f hf => by
    simp only [SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜) (V := F), Set.ofPred_forall]
    exact isClosed_iInter fun φ => isClosed_eq (h (↑φ ∘ₗ f) fun s hs => Set.image_comp φ f s ▸ (hf s hs).image φ).fst' (by fun_prop),
  fun h f hf => f.continuous_of_isClosed_ker ((h _ f hf).preimage (.prodMk_left 0))⟩
