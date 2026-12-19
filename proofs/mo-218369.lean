import OMAStatements.S_mo_218369
open OMA.S_mo_218369

-- Each jet of p is 0 or p, and eventually equals p; jets therefore separate points. A compatible
-- sequence lifts to 0 or to any nonzero term. Homs out of P and L come from WithZero.lift with powersHom and zpowersHom.

theorem OMA.solution : type_of% @OMA.S_mo_218369.main := by
  have L : ∀ p, (∀ n, jet n p = 0 ∨ jet n p = p) ∧ ∀ᶠ n in Filter.atTop, jet n p = p := by
    rintro (_ | k)
    · exact ⟨fun n => .inl rfl, .of_forall fun n => rfl⟩
    · exact ⟨fun n => (em _).elim (.inr <| if_pos ·) (.inl <| if_neg ·),
        (Filter.eventually_gt_atTop k.toAdd).mono fun n h => if_pos h⟩
  refine ⟨fun j hc => existsUnique_of_exists_of_unique ?_ fun p q hp hq => ?_, fun M _ =>
    ⟨(WithZero.lift'.symm.trans (powersHom M).symm).bijective.existsUnique, fun f =>
      ⟨fun ⟨u, hu⟩ => ⟨WithZero.lift' ((Units.coeHom M).comp (zpowersHom Mˣ u)),
        fun n => by simp [mon, ← hu], fun h eh => by ext; simpa [mon, ← hu] using eh 1⟩,
      fun ⟨g, hg, _⟩ => pow_one t ▸ hg 1 ▸ WithZero.coe_ne_zero.isUnit.map g⟩⟩⟩
  · rcases em (∃ k, j k ≠ 0) with ⟨k, hk⟩ | hz
    · refine ⟨j k, fun n => ?_⟩
      have h := hc k (k + n) (by omega)
      rw [← h, ((L _).1 k).resolve_left (h ▸ hk)]
      exact hc n _ (by omega)
    · exact ⟨0, fun n => by simp_all; rfl⟩
  · obtain ⟨n, h1, h2⟩ := ((L p).2.and (L q).2).exists
    rw [← h1, hp, ← hq, h2]
