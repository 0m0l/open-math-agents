import OMAStatements.S_mo_89818
import Mathlib

open OMA.S_mo_89818

theorem OMA.solution : type_of% @OMA.S_mo_89818.main := by
  intro α hα
  constructor
  · intro A Q P M hA hQ hP hM
    have hm : 0 < M := by
      by_contra! hn
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show A - α ≤ 0 by linarith) hn]
    refine ⟨hm, ?_⟩
    by_contra! hn
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hA.le (sub_nonneg.mpr hn),
      mul_pos hα hm]
  · intro c hc
    let t := α / (1 - c)
    have ht : 0 < t := div_pos hα (by linarith)
    have htc : t * (1 - c) = α := div_mul_cancel₀ _ (by linarith)
    have hd : 0 < t + α := by linarith
    refine ⟨-t, 2*t, 1, t/(t+α), by linarith, by linarith, one_pos,
      div_pos ht hd, by ring, ?_, ?_⟩
    · field_simp [hd.ne']; ring
    · rw [lt_div_iff₀ hd]
      nlinarith [mul_pos (sub_pos.mpr hc) hα]

