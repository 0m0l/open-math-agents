import OMAStatements.S_mo_284028
import Mathlib

-- Credit: @pankajarm
theorem OMA.solution : type_of% @OMA.S_mo_284028.main := by
  refine ⟨⟨![0, 0, 1], by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
  · intro m h0 h1 h3
    simp only [OMA.S_mo_284028.ord, Fin.sum_univ_three, OMA.S_mo_284028.ray] at h0 h1 h3 ⊢
    simp at h0 h1 h3 ⊢
    have : (m 0 : ℚ) + m 1 + m 2 = 1 := by exact_mod_cast (by linarith : m 0 + m 1 + m 2 = 1)
    rw [this]; norm_num
  · funext i; fin_cases i <;> decide
  · intro c hc
    simp only [OMA.S_mo_284028.charts, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact ⟨![0, 3, 0], by decide⟩
    · exact ⟨![3, 0, 0], by decide⟩
    · exact ⟨![0, 0, 2], by decide⟩
    · exact ⟨![0, 1, 1], by decide⟩
    · exact ⟨![1, 0, 1], by decide⟩
