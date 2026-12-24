import OMAStatements.S_mo_384363

open OMA.S_mo_384363

theorem OMA.solution : type_of% @OMA.S_mo_384363.main := by
  intro M m₁ m₂ e₁ e₂ h₁ h₂ interchange
  have left₁ (x : M) := (h₁ x).1
  have right₁ (x : M) := (h₁ x).2
  have left₂ (x : M) := (h₂ x).1
  have right₂ (x : M) := (h₂ x).2
  have he : e₁ = e₂ := by
    simpa only [left₁, right₁, left₂, right₂] using interchange e₁ e₂ e₂ e₁
  subst e₂
  have hm : m₁ = m₂ := by
    funext a b
    simpa only [left₁, right₁, left₂, right₂] using interchange a e₁ e₁ b
  subst m₂
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro a b
    simpa only [left₁, right₁] using interchange e₁ a b e₁
  · intro a b c
    simpa only [left₁, right₁] using interchange a b e₁ c
