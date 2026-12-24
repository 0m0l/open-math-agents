import OMAStatements.S_mo_148551
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_148551.main := by
  intro E hE
  refine ⟨?_, ?_⟩
  · intro z hz h
    have := hE z hz
    rw [h, norm_zero] at this
    exact absurd this (not_lt.mpr (norm_nonneg _))
  · intro θ hθ z h
    have h1 : E z = -(θ * OMA.S_mo_148551.sharp E z) := eq_neg_of_add_eq_zero_left h
    have h2 : ‖E z‖ = ‖E ((starRingEnd ℂ) z)‖ := by
      rw [h1, norm_neg, norm_mul, hθ, one_mul]
      unfold OMA.S_mo_148551.sharp
      rw [RCLike.norm_conj]
    rcases lt_trichotomy z.im 0 with hz | hz | hz
    · have := hE ((starRingEnd ℂ) z) (by simpa using hz)
      rw [Complex.conj_conj, h2] at this
      exact absurd this (lt_irrefl _)
    · exact hz
    · have := hE z hz
      rw [h2] at this
      exact absurd this (lt_irrefl _)
