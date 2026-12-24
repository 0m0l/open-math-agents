import OMAStatements.S_mo_452062

open TrivSqZeroExt

theorem OMA.solution : type_of% @OMA.S_mo_452062.main := by
  intro k _ _
  have hne : (DualNumber.eps : DualNumber k) ≠ 0 := by
    intro h
    exact one_ne_zero (show (1 : k) = 0 from congrArg TrivSqZeroExt.snd h)
  refine ⟨?_, ?_, ?_⟩
  · intro hred
    exact hne (IsNilpotent.eq_zero ⟨2, DualNumber.eps_pow_two⟩)
  · rintro ⟨g, hg⟩
    have h := DFunLike.congr_fun hg DualNumber.eps
    change g 0 = DualNumber.eps at h
    exact hne (h.symm.trans (map_zero g))
  · intro R _ _ f
    have kill (a : k) : f (inr a) = 0 := by
      apply IsNilpotent.eq_zero
      exact ⟨2, by rw [sq, ← map_mul, inr_mul_inr, map_zero]⟩
    refine ⟨kill 1, f.comp (inlHom k k), ?_, ?_⟩
    · apply RingHom.ext
      intro x
      change f (inl x.fst) = f x
      have h := congrArg f (inl_fst_add_inr_snd_eq x)
      rwa [map_add, kill, add_zero] at h
    · intro g hg
      apply RingHom.ext
      intro a
      exact DFunLike.congr_fun hg (inl a)
