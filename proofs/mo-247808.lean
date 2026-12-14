import OMAStatements.S_mo_247808

/-! Stix, *Rational Points and Arithmetic of Fundamental Groups*, p. xiv,
states the étale case. The discussion at https://mathoverflow.net/a/252053
explains preservation of the section under transport. -/

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_247808.main := by
  intro C D _ _ Fa Fx R B ia ix s hs γ hγ
  unfold Aut at *
  constructor
  · intro g
    simp only [Functor.mapIso_trans, Functor.mapIso_symm, hγ]
    apply Iso.ext
    simpa [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc] using
      congrArg Iso.hom (hs g)
  · intro t
    constructor
    · rintro ⟨δ, hδ, ht⟩
      refine ⟨γ.symm ≪≫ δ, ?_, ?_⟩
      · simp only [Functor.mapIso_trans, Functor.mapIso_symm, hγ, hδ, Iso.symm_self_id]
      · intro g
        rw [ht g]
        apply Iso.ext
        simp [Iso.trans_hom, Iso.symm_hom]
    · rintro ⟨k, hk, ht⟩
      refine ⟨γ ≪≫ k, ?_, ?_⟩
      · rw [Functor.mapIso_trans, hγ, hk, Iso.trans_refl]
      · intro g
        rw [ht g]
        apply Iso.ext
        simp [Iso.trans_hom, Iso.symm_hom]
