import OMAStatements.S_mo_431153
import Mathlib.Analysis.Calculus.Deriv.Add

open OMA.S_mo_431153

theorem OMA.solution : type_of% @OMA.S_mo_431153.main := by
  intro T t σ hle f g f' g' hf hg
  by_cases hlt : t < σ
  · simp only [HasDeltaDerivAt, if_pos hlt] at hf hg ⊢
    have hne : σ - t ≠ 0 := sub_ne_zero.mpr hlt.ne'
    refine ⟨?_, ?_, ?_⟩
    · rw [hf, hg]
      field_simp [hne]
      ring
    · rw [hf, hg]
      field_simp [hne]
      ring
    · rw [hf, hg]
      field_simp [hne]
      ring
  · have heq : σ = t := le_antisymm (not_lt.mp hlt) hle
    simp only [HasDeltaDerivAt, if_neg hlt] at hf hg ⊢
    refine ⟨HasDerivWithinAt.fun_add hf hg, ?_, ?_⟩
    · rw [heq]
      exact hf.fun_mul hg
    · rw [heq]
      have hmul := hf.fun_mul hg
      have hval : f' * g t + f t * g' = f t * g' + f' * g t := by ring
      rwa [hval] at hmul
