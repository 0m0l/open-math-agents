import OMAStatements.S_mo_452062

private lemma eps_ne_zero (k : Type) [CommRing k] [Nontrivial k] :
    (DualNumber.eps : DualNumber k) ≠ 0 := by
  intro h
  have h1 : TrivSqZeroExt.snd (DualNumber.eps : DualNumber k) = TrivSqZeroExt.snd (0 : DualNumber k) :=
    congrArg TrivSqZeroExt.snd h
  rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at h1
  exact one_ne_zero h1

private lemma eps_sq_zero (k : Type) [CommRing k] :
    (DualNumber.eps : DualNumber k) ^ 2 = 0 := by
  rw [sq, DualNumber.eps_mul_eps]

theorem OMA.solution : type_of% @OMA.S_mo_452062.main := by
  intro k _ _
  refine ⟨?_, ?_, ?_⟩
  · intro hred
    exact eps_ne_zero k (eq_zero_of_pow_eq_zero (eps_sq_zero k))
  · rintro ⟨g, hg⟩
    have h1 := congrArg (fun φ => φ DualNumber.eps) hg
    simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, TrivSqZeroExt.fstHom_apply] at h1
    have hfst : TrivSqZeroExt.fst (DualNumber.eps : DualNumber k) = 0 := DualNumber.fst_eps
    rw [hfst, map_zero] at h1
    exact eps_ne_zero k h1.symm
  · intro R _ _ f
    have hfeps : f DualNumber.eps = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 2)
      rw [← map_pow, eps_sq_zero, map_zero]
    refine ⟨hfeps, f.comp (TrivSqZeroExt.inlHom k k), ?_, ?_⟩
    · apply RingHom.ext
      intro x
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.inlHom_apply]
      have hx : x = TrivSqZeroExt.inl (TrivSqZeroExt.fst x) +
          TrivSqZeroExt.inl (TrivSqZeroExt.snd x) * DualNumber.eps := by
        apply TrivSqZeroExt.ext
        · simp [DualNumber.fst_eps]
        · simp [DualNumber.snd_eps, DualNumber.fst_eps]
      conv_rhs => rw [hx]
      rw [map_add, map_mul, hfeps, mul_zero, add_zero]
    · intro g hg
      ext r
      have h1 := congrArg (fun φ => φ (TrivSqZeroExt.inl r)) hg
      simpa [RingHom.comp_apply, TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.inlHom_apply] using h1
