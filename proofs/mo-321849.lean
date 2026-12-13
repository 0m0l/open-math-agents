import OMAStatements.S_mo_321849
import Mathlib

open OMA.S_mo_321849


theorem OMA.solution : type_of% @OMA.S_mo_321849.main := by
  intro I x
  simp only [x, I]
  refine ⟨fun h => ?_, ?_⟩
  · rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at h
    have := h 1 (by norm_num)
    simp at this
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
