import OMAStatements.S_mo_262877

-- Problem: mo-262877
-- Statement: statements/mo-262877.lean (declaration OMA.S_mo_262877.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_262877.main := by
  intro R _ _ _ _ K hK 𝒜 h𝒜 ε T hT
  have hsm : ∀ (c : ℂ) (x : R), x ∈ K → c • x ∈ K := fun c x hx => by
    rw [Algebra.smul_def]; exact K.mul_mem_left _ _ hx
  obtain ⟨D, hD⟩ : ∃ D : R, D = (1/2 : ℂ) • (star T - T) := ⟨_, rfl⟩
  have hS : (1 / 2 : ℂ) • (T + star T) = T + D := by
    rw [hD]; module
  rw [hS]
  have hDa : ∀ a ∈ 𝒜, D * a ∈ K := by
    intro a ha
    have h := hsm (-(1/2:ℂ)) _ (hT a ha).2.2
    have e : D * a = (-(1/2:ℂ)) • ((T - star T) * a) := by
      simp only [hD, smul_mul_assoc, sub_mul]; module
    rw [e]; exact h
  have hsD : ∀ a ∈ 𝒜, a * D ∈ K := by
    intro a ha
    have h := hsm (1/2:ℂ) _ (hK _ (hT (star a) (h𝒜 a ha)).2.2)
    have e : a * D = (1/2:ℂ) • star ((T - star T) * star a) := by
      simp [hD, star_mul, star_sub, star_star, mul_smul_comm]
    rw [e]; exact h
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨h1, h2, h3⟩ := hT a ha
    refine ⟨?_, ?_, ?_⟩
    · have e : (T+D)*a - ε a • (a*(T+D)) = (T*a - ε a • (a*T)) + (D*a - ε a • (a*D)) := by
        rw [add_mul, mul_add, smul_add]; abel
      rw [e]; exact K.add_mem h1 (K.sub_mem (hDa a ha) (hsm _ _ (hsD a ha)))
    · have e : ((T+D)*(T+D) - 1)*a = (T*T-1)*a + T*(D*a) + D*(T*a) + D*(D*a) := by noncomm_ring
      have e2 : D*(T*a) = D*(T*a - ε a • (a*T)) + ε a • ((D*a)*T) := by
        rw [mul_sub, mul_smul_comm]; simp only [mul_assoc]; abel
      rw [e, e2]
      refine K.add_mem (K.add_mem (K.add_mem h2 (K.mul_mem_left _ _ (hDa a ha))) (K.add_mem (K.mul_mem_left _ _ h1) (hsm _ _ (K.mul_mem_right _ _ (hDa a ha))))) (K.mul_mem_left _ _ (hDa a ha))
    · have e : T + D - star (T + D) = 0 := by
        simp [hD, star_add, star_smul, star_sub]; module
      rw [e, zero_mul]; exact K.zero_mem
  · intro a ha
    have e : (T - (T + D)) * a = -(D * a) := by noncomm_ring
    rw [e]; exact K.neg_mem (hDa a ha)
  · intro γ hγ hs hodd
    have h1 : γ * star T * γ = -star T := by
      have := congrArg star hodd
      simpa [star_mul, hs, mul_assoc] using this
    have e : γ * (T + D) * γ = γ*T*γ + γ*D*γ := by noncomm_ring
    have e2 : γ*D*γ = (1/2:ℂ) • (γ*star T*γ - γ*T*γ) := by
      simp [hD, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
    rw [e, e2, h1, hodd, hD]; module
