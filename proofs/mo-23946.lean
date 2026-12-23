import OMAStatements.S_mo_23946
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_23946.main := by
  intro x
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have := Real.pi_pos
    field_simp at hn
    nlinarith [hn]
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩
