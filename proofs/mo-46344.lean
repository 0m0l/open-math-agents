import OMAStatements.S_mo_46344
open OMA.S_mo_46344

theorem OMA.solution : type_of% @OMA.S_mo_46344.main := by
  intro A B C _ _ _ T
  have comm : ∀ x, T.del6 (T.stack5 x) = x + T.stack4 (T.del5 x) := by
    apply T.generate
    · simp
    · exact T.deleteTop
    · intro x y hx hy
      simp only [map_add, hx, hy]
      abel
    · intro x hx
      simp only [map_neg, hx]
      abel
  have down (x : B) (h : Two x) : Two (T.del5 x) := by
    unfold Two at *
    rw [← map_add, h, map_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro free
    have split (x : B) (h : Two x) : T.del6 (T.stack5 x) = x := by
      rw [comm, free _ (down x h), map_zero, add_zero]
    constructor
    · intro x h
      refine ⟨?_, split x h⟩
      unfold Two at h ⊢
      rw [← map_add, h, map_zero]
    · intro x y hx hy he
      exact (split x hx).symm.trans ((congrArg T.del6 he).trans (split y hy))
  · intro x hx hn hz
    have e := comm x
    rw [hz, map_zero] at e
    have eq : T.stack4 (T.del5 x) = x := add_left_cancel (e.symm.trans hx.symm)
    refine ⟨_, down x hx, ?_, eq⟩
    intro h
    exact hn (eq.symm.trans (by rw [h, map_zero]))
  · intro U V F _ _ _ r s l gen x hx f
    have nat : ∀ y, s (T.stack5 y) = l (r y) := by
      apply T.generate
      · simp
      · exact gen
      · intro a b ha hb
        simp only [map_add, ha, hb]
      · intro a ha
        simp only [map_neg, ha]
    rw [nat, hx, map_zero, map_zero]
