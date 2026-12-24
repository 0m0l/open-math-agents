import OMAStatements.S_mo_476811

open OMA.S_mo_476811 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_476811.main := by
  intro n hn
  have hn0 : 0 < n := by omega
  refine ⟨?_, ?_⟩
  · intro R _
    constructor
    · intro a
      refine ⟨Finset.univ.sum (fun j : Fin n => monomial j.val (a j)), ?_⟩
      intro i
      simp only [finsetSum_coeff, coeff_monomial, Fin.val_inj]
      simp
    · intro f g
      rw [X_pow_dvd_iff]
      simp only [coeff_sub, sub_eq_zero]
      exact ⟨fun h i => h i.val i.isLt, fun h d hd => h ⟨d, hd⟩⟩
  · intro k _
    refine ⟨?_, dvd_rfl, ?_, ?_⟩
    · intro h
      exact one_ne_zero (by simpa only [coeff_X_one] using
        (X_pow_dvd_iff.mp h) 1 (by omega))
    · intro t a b
      rw [sub_eq_zero]
      constructor
      · rintro ⟨ha, hb⟩
        exact ⟨ha, eq_zero_of_pow_eq_zero hb⟩
      · rintro ⟨ha, rfl⟩
        exact ⟨ha, zero_pow (Nat.ne_of_gt hn0)⟩
    · intro s t h
      let f : k[X][X] := C (X - C s)
      have hs : inFiber n s f := by
        simp [inFiber, f, coe_evalRingHom, eval_sub]
      have ht : inFiber n t f := (h f).mp hs
      unfold inFiber at ht
      have hz := (X_pow_dvd_iff.mp ht) 0 hn0
      exact (sub_eq_zero.mp (by simpa [f, coe_evalRingHom, eval_sub] using hz)).symm
