import OMAStatements.S_mo_389267

theorem OMA.solution : type_of% @OMA.S_mo_389267.main := by
  intro R G _ _ _ _ F
  have hmem : ∀ g : G, g ∈ OMA.S_mo_389267.saturation F ↔ ∃ r : R, r ≠ 0 ∧ r • g ∈ F := by
    intro g
    simp only [OMA.S_mo_389267.saturation, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨r, hr, hrg⟩
      refine ⟨r, hr, ?_⟩
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
      exact hrg
    · rintro ⟨r, hr, hrg⟩
      refine ⟨r, hr, ?_⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact hrg
  refine ⟨hmem, ?_, ?_, ?_⟩
  · intro g hg
    rw [hmem]
    exact ⟨1, one_ne_zero, by simpa using hg⟩
  · rw [eq_bot_iff]
    intro x hx
    rcases Submodule.Quotient.mk_surjective _ x with ⟨g, rfl⟩
    rcases hx with ⟨r, hr, hrg⟩
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, hmem]
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hmem] at hrg
    rcases hrg with ⟨s, hs, hsrg⟩
    exact ⟨s * r, mul_ne_zero hs hr, by rwa [mul_smul]⟩
  · intro H hFH hH g hg
    rw [hmem] at hg
    rcases hg with ⟨r, hr, hrg⟩
    have hq : (Submodule.Quotient.mk g : G ⧸ H) ∈ OMA.S_mo_389267.torsionSubmodule R (G ⧸ H) := by
      refine ⟨r, hr, ?_⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact hFH hrg
    rw [hH, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hq
    exact hq
