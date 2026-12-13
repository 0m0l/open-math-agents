import OMAStatements.S_mo_144206

open OMA.S_mo_144206

theorem OMA.solution : type_of% @OMA.S_mo_144206.main := by
  have hm (x : A) : eps * x = TrivSqZeroExt.inr x.fst := by
    apply TrivSqZeroExt.ext <;> simp [eps, smul_eq_mul]
  have he : eps ≠ 0 := by
    intro h
    have hs := congrArg (fun x : A => x.snd) h
    norm_num [eps] at hs
  refine ⟨he, by simp [eps], ?_, ?_⟩
  · intro x
    constructor
    · intro h
      rw [hm] at h
      have hx : x.fst = 0 := by
        simpa using congrArg (fun z : A => z.snd) h
      refine ⟨TrivSqZeroExt.inl x.snd, ?_⟩
      rw [hm]
      apply TrivSqZeroExt.ext <;> simp [hx]
    · rintro ⟨y, rfl⟩
      rw [← mul_assoc]
      simp [eps]
  · intro x hx
    rw [hm, hx]
    exact he
