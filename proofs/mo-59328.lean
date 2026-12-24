import OMAStatements.S_mo_59328

open PrimeSpectrum

theorem OMA.solution : type_of% @OMA.S_mo_59328.main := by
  intro k A _ _ _ _ _ U
  let f := (Unitization.fstHom k A).toRingHom
  have inr_idempotent (a : A) :
      IsIdempotentElem (Unitization.inr a : Unitization k A) ↔ IsIdempotentElem a := by
    simp only [IsIdempotentElem, ← Unitization.inr_mul, Unitization.inr_inj]
  constructor
  · intro ⟨hU, havoid⟩
    obtain ⟨e, ⟨he, hUe⟩, huniq⟩ :=
      existsUnique_idempotent_basicOpen_eq_of_isClopen hU
    have hnil : IsNilpotent (f e) := by
      apply (basicOpen_eq_bot_iff _).mp
      apply SetLike.ext
      intro p
      refine iff_of_false ?_ (Set.notMem_empty p)
      intro hp
      apply havoid p
      rw [hUe]
      exact hp
    have hzero : f e = 0 := (he.map f).eq_zero_of_isNilpotent hnil
    have hrepr : (Unitization.inr e.snd : Unitization k A) = e :=
      Unitization.ext hzero.symm rfl
    refine ⟨e.snd, ⟨(inr_idempotent _).mp (hrepr ▸ he), hUe.trans ?_⟩, ?_⟩
    · rw [hrepr]
    · intro a ha
      apply Unitization.inr_injective (R := k)
      rw [hrepr]
      exact huniq (Unitization.inr a) ⟨(inr_idempotent _).mpr ha.1, ha.2⟩
  · rintro ⟨a, ⟨ha, rfl⟩, _⟩
    refine ⟨PrimeSpectrum.isClopen_iff.mpr ⟨Unitization.inr a, (inr_idempotent a).mpr ha, rfl⟩,
      fun p hp => ?_⟩
    change (0 : k) ∉ p.asIdeal at hp
    exact hp p.asIdeal.zero_mem
