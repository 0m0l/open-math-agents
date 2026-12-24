import OMAStatements.S_mo_460173
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_460173.main := by
  intro s hz hs
  have h1 : s.re < 1 := by
    by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hz
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [riemannZeta_one_sub, hz, mul_zero]
    · intro n hn
      rw [hn] at hs
      simp only [Complex.neg_re, Complex.natCast_re] at hs
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · intro h
      rw [h] at h1
      simp at h1
  · simp only [Complex.sub_re, Complex.one_re]; linarith
  · simp only [Complex.sub_re, Complex.one_re]; linarith
