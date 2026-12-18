import OMAStatements.S_mo_225648
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_225648.main := by
  refine ⟨![![1, 0, 0], ![0, 1/2, 1/2]], ![1/2, 1/2, 0], ?_, ?_, ?_, ?_⟩
  · intro x
    fin_cases x <;>
      refine ⟨fun i => ?_, ?_⟩ <;> (try fin_cases i) <;> simp [Fin.sum_univ_three] <;> norm_num
  · refine ⟨fun i => ?_, ?_⟩ <;> (try fin_cases i) <;> simp [Fin.sum_univ_three] <;> norm_num
  · intro E
    simp only [Fin.exists_fin_two]
    fin_cases E <;> simp <;> norm_num
  · rintro ⟨μ, ⟨hμ0, hμ⟩, h⟩
    have h0 := h 0
    have h2 := h 2
    simp [Fin.sum_univ_two] at h0 h2 hμ
    linarith
