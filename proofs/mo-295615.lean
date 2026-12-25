import OMAStatements.S_mo_295615
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_295615.main := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro k _ _ x
    constructor
    · intro hx
      have h : (x - 1)^3 = 0 := by
        rw [sub_pow_char, hx, one_pow, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
    · rintro rfl
      exact one_pow _
  · intro a b generic special ha hb hg hs
    have ha' : a = 1 := by omega
    subst a b generic special
    decide
