import OMAStatements.S_arxiv_2512_02570
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_02570.main := by
  intro m₁ m₂ n₁ n₂ h
  obtain ⟨t, ht⟩ : ∃ t, (m₁ - n₁) + (m₂ - n₂) = 2 * t := ⟨((m₁ - n₁) + (m₂ - n₂)) / 2, by omega⟩
  refine ⟨t, (m₁ - n₁) + t, ?_⟩
  ext <;> simp <;> omega
