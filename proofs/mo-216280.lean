import OMAStatements.S_mo_216280
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_216280.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun s => ?_⟩
    simp [OMA.S_mo_216280.normSq]
    nlinarith [sq_nonneg (s - 1 / 2)]
  · refine ⟨2 / 5, ⟨by norm_num, by norm_num⟩, fun s => ?_⟩
    simp [OMA.S_mo_216280.normSq]
    nlinarith [sq_nonneg (s - 2 / 5)]
  · refine ⟨3 / 5, ⟨by norm_num, by norm_num⟩, fun s => ?_⟩
    simp [OMA.S_mo_216280.normSq]
    nlinarith [sq_nonneg (s - 3 / 5)]
  · rintro ⟨t, ⟨ht0, ht1⟩, h⟩
    have h1 := h (3 / 2)
    simp [OMA.S_mo_216280.normSq] at h1
    nlinarith
  all_goals simp [Matrix.det_fin_two]
