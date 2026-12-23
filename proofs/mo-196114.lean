import OMAStatements.S_mo_196114

-- Problem: Implicit function theorem for singularities
-- Upstream: formal-conjectures statements/mo-196114.lean:0 (declaration OMA.S_mo_196114.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_196114 in
theorem OMA.solution : type_of% @OMA.S_mo_196114.main := by
  -- derivative of g
  have hD : ∀ p : C4, ∃ L : C4 →L[ℂ] ℂ, HasFDerivAt g L p ∧ ∀ v : C4,
      L v = 2 * p 0 * v 0 + 4 * p 1 ^ 3 * v 1 + 4 * p 2 ^ 3 * v 2 + 3 * p 3 ^ 2 * v 3 := by
    intro p
    have h0 := (hasFDerivAt_apply (𝕜 := ℂ) (0 : Fin 4) p).pow 2
    have h1 := (hasFDerivAt_apply (𝕜 := ℂ) (1 : Fin 4) p).pow 4
    have h2 := (hasFDerivAt_apply (𝕜 := ℂ) (2 : Fin 4) p).pow 4
    have h3 := (hasFDerivAt_apply (𝕜 := ℂ) (3 : Fin 4) p).pow 3
    have := ((h0.add h1).add h2).add h3
    refine ⟨_, this, fun v => ?_⟩
    simp
  have key : ∀ φ : ℂ → ℂ, ContinuousAt φ 0 → (∀ᶠ ζ in nhdsWithin (0:ℂ) {0}ᶜ, φ ζ = 0) →
      φ 0 = 0 := by
    intro φ hc hev
    have h1 : Filter.Tendsto φ (nhdsWithin (0:ℂ) {0}ᶜ) (nhds (φ 0)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto φ (nhdsWithin (0:ℂ) {0}ᶜ) (nhds 0) :=
      tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    exact tendsto_nhds_unique h1 h2
  have fac : ∀ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 → φ 0 = 0 →
      ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ ∀ ζ, φ ζ = ζ * u ζ := by
    intro φ hφ h0
    obtain ⟨p, hp⟩ := hφ
    refine ⟨dslope φ 0, ⟨_, hp.has_fpower_series_dslope_fslope⟩, fun ζ => ?_⟩
    have := sub_smul_dslope φ 0 ζ
    simp only [sub_zero, h0, smul_eq_mul] at this
    exact this.symm
  refine ⟨by simp [g], ?_, ?_, ?_, ?_⟩
  · obtain ⟨L, hL, hLv⟩ := hD 0
    rw [hL.fderiv]
    ext v
    simp [hLv]
  · intro p _ hp
    obtain ⟨L, hL, hLv⟩ := hD p
    rw [hL.fderiv] at hp
    have e : ∀ v, L v = 0 := fun v => by rw [hp]; rfl
    have e0 := e (Pi.single 0 1)
    have e1 := e (Pi.single 1 1)
    have e2 := e (Pi.single 2 1)
    have e3 := e (Pi.single 3 1)
    simp [hLv] at e0 e1 e2 e3
    funext i
    fin_cases i <;> simp [e0, e1, e2, e3]
  · intro t
    refine ⟨fun _ => t, ?_, rfl⟩
    obtain ⟨L, hL, hLv⟩ := hD 0
    show fderiv ℂ g 0 _ = 0
    rw [hL.fderiv, hLv]
    simp
  · rintro ⟨f, hfa, hf0, hev⟩
    have hc : ∀ i, AnalyticAt ℂ (fun ζ => f ζ i) 0 := fun i => analyticAt_pi_iff.1 hfa i
    obtain ⟨u, hu, hxu⟩ := fac _ (hc 0) (by simp [hf0])
    obtain ⟨v, hv, hyv⟩ := fac _ (hc 1) (by simp [hf0])
    obtain ⟨w, hw, hzw⟩ := fac _ (hc 2) (by simp [hf0])
    have hev' : ∀ᶠ ζ in nhdsWithin (0:ℂ) {0}ᶜ,
        ζ ≠ 0 ∧ (ζ * u ζ) ^ 2 + (ζ * v ζ) ^ 4 + (ζ * w ζ) ^ 4 + ζ ^ 3 = 0 := by
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with ζ hζ hne
      refine ⟨hne, ?_⟩
      obtain ⟨hg0, hh⟩ := hζ
      simp only [g, h] at hg0 hh
      rw [hxu, hyv, hzw, hh] at hg0
      exact hg0
    have hu0 : u 0 = 0 := by
      have := key (fun ζ => u ζ ^ 2 + ζ ^ 2 * (v ζ ^ 4 + w ζ ^ 4) + ζ)
        (by fun_prop) ?_
      · simpa using this
      filter_upwards [hev'] with ζ ⟨hne, hE⟩
      have h2 : ζ ^ 2 * (u ζ ^ 2 + ζ ^ 2 * (v ζ ^ 4 + w ζ ^ 4) + ζ) = 0 := by
        rw [← hE]; ring
      rcases mul_eq_zero.1 h2 with h | h
      · simp at h; exact absurd h hne
      · exact h
    obtain ⟨u1, hu1, huu⟩ := fac u hu hu0
    have := key (fun ζ => ζ * (u1 ζ ^ 2 + v ζ ^ 4 + w ζ ^ 4) + 1) (by fun_prop) ?_
    · simp at this
    filter_upwards [hev'] with ζ ⟨hne, hE⟩
    have h2 : ζ ^ 3 * (ζ * (u1 ζ ^ 2 + v ζ ^ 4 + w ζ ^ 4) + 1) = 0 := by
      rw [← hE, huu]; ring
    rcases mul_eq_zero.1 h2 with h | h
    · simp at h; exact absurd h hne
    · exact h
