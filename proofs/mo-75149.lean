import OMAStatements.S_mo_75149
theorem OMA.solution : type_of% @OMA.S_mo_75149.main := by
  intro G V _ _ _ _ ρ c hc hlocal
  have := Fact.mk Nat.prime_two
  obtain ⟨w, hw⟩ := hlocal 2
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℚ_[2])
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℚ_[2]).injective)
  let R := (TensorProduct.rid ℚ V).toLinearMap ∘ₗ TensorProduct.map LinearMap.id r
  refine ⟨R w, fun g => ?_⟩
  have h := congrArg R (hw g)
  have hc : R ∘ₗ TensorProduct.map (ρ g) LinearMap.id = ρ g ∘ₗ R :=
    TensorProduct.ext' fun v a => by simp [R]
  rw [map_sub, ← LinearMap.comp_apply, hc] at h
  simpa [R, show r 1 = 1 by simpa using LinearMap.congr_fun hr 1] using h
