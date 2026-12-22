import OMAStatements.S_mo_334686

theorem OMA.solution : type_of% @OMA.S_mo_334686.main := by
  refine ⟨?_, ?_⟩
  · intro E₁₀ H₁ E₀₁ E₂₀ _ _ _ _ f g d₂ hf_inj hfg hgd
    have hker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr hf_inj
    have hcod : ∀ x : H₁, g x ∈ LinearMap.ker d₂ := fun x => hgd ▸ LinearMap.mem_range_self g x
    let g' : H₁ →ₗ[ℤ] LinearMap.ker d₂ := g.codRestrict (LinearMap.ker d₂) hcod
    have hg'_ker : LinearMap.ker g' = LinearMap.range f := by
      rw [hfg]
      ext x
      simp [g']
    have hg'_surj : Function.Surjective g' := by
      rintro ⟨y, hy⟩
      rw [← hgd] at hy
      rcases hy with ⟨x, hx⟩
      exact ⟨x, Subtype.ext hx⟩
    let gBar : (H₁ ⧸ LinearMap.range f) →ₗ[ℤ] LinearMap.ker d₂ :=
      Submodule.liftQ (LinearMap.range f) g' (le_of_eq hg'_ker.symm)
    have hgBar_bij : Function.Bijective gBar := by
      constructor
      · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro q hq
        refine Submodule.Quotient.induction_on _ q (fun x hx => ?_) hq
        have hx' : x ∈ LinearMap.ker g' := LinearMap.mem_ker.mpr hx
        rw [hg'_ker] at hx'
        exact (Submodule.Quotient.mk_eq_zero _).mpr hx'
      · intro y
        rcases hg'_surj y with ⟨x, rfl⟩
        exact ⟨Submodule.Quotient.mk x, rfl⟩
    let e : (H₁ ⧸ LinearMap.range f) ≃ₗ[ℤ] LinearMap.ker d₂ :=
      LinearEquiv.ofBijective gBar hgBar_bij
    refine ⟨hker, ⟨e⟩, ?_⟩
    constructor
    · intro ⟨_, hsurj⟩
      rw [Submodule.eq_bot_iff]
      intro y hy
      rw [← hgd] at hy
      rcases hy with ⟨x, rfl⟩
      rcases hsurj x with ⟨a, rfl⟩
      have hmem : f a ∈ LinearMap.ker g := hfg ▸ LinearMap.mem_range_self f a
      exact LinearMap.mem_ker.mp hmem
    · intro hkd
      refine ⟨hf_inj, fun x => ?_⟩
      have hgx : g x = 0 := by
        have hmem : g x ∈ LinearMap.ker d₂ := hcod x
        rwa [hkd, Submodule.mem_bot] at hmem
      have hx : x ∈ LinearMap.range f := hfg.symm ▸ LinearMap.mem_ker.mpr hgx
      exact hx
  · refine ⟨PUnit, ℤ, ℤ, PUnit, inferInstance, inferInstance, inferInstance, inferInstance,
      0, LinearMap.id, 0, ?_, ?_, ?_, ?_⟩
    · intro x y _
      exact Subsingleton.elim x y
    · ext x
      simp
    · ext x
      simp
    · intro ⟨_, hsurj⟩
      rcases hsurj 1 with ⟨x, hx⟩
      have : (0 : ℤ) = 1 := hx
      exact zero_ne_one this
