import OMAStatements.S_mo_25018

/-!
Source: https://mathoverflow.net/questions/25018
Credit: @Kay0k1

Split regular polygon model on field-valued points: deleting zero and infinity on each projective line gives units times the cyclic component index. This computes the smooth point set, not the Neron mapping property or group scheme.
-/

open OMA.S_mo_25018

theorem OMA.solution : type_of% @OMA.S_mo_25018.main := by
  intro K inst n hn
  refine ⟨{ toFun := fun p => (Units.mk0 (p.val.1.getD 0) ?_, p.val.2)
            invFun := fun q => ⟨(some (q.1 : K), q.2), by simp [Units.ne_zero]⟩
            left_inv := ?_
            right_inv := ?_ }⟩
  · rcases p with ⟨⟨_ | x, i⟩, hp⟩
    · exact (hp.1 rfl).elim
    · exact fun hx => hp.2 (congrArg some hx)
  · rintro ⟨⟨_ | x, i⟩, hp⟩
    · exact (hp.1 rfl).elim
    · rfl
  · intro q
    apply Prod.ext
    · apply Units.ext
      rfl
    · rfl
