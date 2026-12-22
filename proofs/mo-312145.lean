import OMAStatements.S_mo_312145
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_312145.main := by
  intro A _ _
  refine ⟨PowerSeries.mk 1, ⟨1 - Polynomial.X, ?_⟩, ?_⟩
  · simpa using PowerSeries.mk_one_mul_one_sub_eq_one (S := A)
  · intro h
    have := h 1 le_rfl
    exact not_isNilpotent_one this
