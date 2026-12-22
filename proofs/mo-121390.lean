import OMAStatements.S_mo_121390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_121390.main := by
  intro m n C b
  constructor
  · rintro ⟨x, hx⟩ i hi
    obtain ⟨j, hj, hxj⟩ := (hx i).2 hi
    refine ⟨j, hj, fun k hk => ?_⟩
    by_contra h
    have h1 : C k j = true := by simpa using h
    have := (hx k).1 ⟨j, h1, hxj⟩
    simp [hk] at this
  · intro h
    refine ⟨fun j => decide (∀ k, b k = false → C k j = false), fun i => ?_⟩
    constructor
    · rintro ⟨j, hj, hxj⟩
      by_contra hb
      have hb' : b i = false := by simpa using hb
      have := of_decide_eq_true hxj i hb'
      simp [hj] at this
    · intro hi
      obtain ⟨j, hj, hk⟩ := h i hi
      exact ⟨j, hj, decide_eq_true hk⟩
