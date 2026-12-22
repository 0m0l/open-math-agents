import OMAStatements.S_arxiv_2104_01251

open OMA.S_arxiv_2104_01251 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_01251.main := by
  intro C _ μ hμ G _ a longitude ρ L M h
  constructor
  · rintro ⟨R, hR, -⟩
    have e : ∀ i, ρ i (a i μ) = R (Monoid.PushoutI.base a μ) := by
      intro i
      rw [← hR i, MonoidHom.comp_apply, Monoid.PushoutI.of_apply_eq_base]
    rw [e false, e true]
  · intro hm
    have hf : ∀ i, (ρ i).comp (a i) = (ρ false).comp (a false) := by
      intro i
      ext1 c
      obtain ⟨k, rfl⟩ := hμ c
      cases i
      · rfl
      · simp only [MonoidHom.comp_apply, map_zpow, hm]
    refine ⟨Monoid.PushoutI.lift ρ ((ρ false).comp (a false)) hf, ?_, ?_⟩
    · intro i
      ext1 g
      simp [Monoid.PushoutI.lift_of]
    · rw [map_mul, Monoid.PushoutI.lift_of, Monoid.PushoutI.lift_of,
        Monoid.PushoutI.lift_base, MonoidHom.comp_apply]
      obtain ⟨h1, h2, h3, h4⟩ := h false
      obtain ⟨h5, h6, h7, h8⟩ := h true
      refine ⟨?_, h2, ?_, h4⟩
      · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h1, h5]
        ring
      · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h3, h5, h7]
        ring
