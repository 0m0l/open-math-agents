import OMAStatements.S_mo_144206
import Mathlib

open OMA.S_mo_144206

theorem OMA.solution : type_of% @OMA.S_mo_144206.main := by
  unfold eps
  constructor
  · intro h
    have := congrArg TrivSqZeroExt.snd h
    norm_num at this
  constructor
  · ext <;> simp
  constructor
  · intro x
    constructor
    · intro h
      have hx : x.fst = 0 := by
        have := congrArg TrivSqZeroExt.snd h
        simpa using this
      refine ⟨TrivSqZeroExt.inl x.snd, ?_⟩
      ext <;> simp [hx]
    · rintro ⟨y, rfl⟩
      ext <;> simp
  · intro x hx h
    have hh := congrArg TrivSqZeroExt.snd h
    simpa [hx] using hh
