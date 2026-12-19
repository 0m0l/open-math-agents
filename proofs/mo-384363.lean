import OMAStatements.S_mo_384363

open OMA.S_mo_384363

theorem OMA.solution : type_of% @OMA.S_mo_384363.main := by
  intro M m₁ m₂ e₁ e₂ h₁ h₂ hint
  have he : e₁ = e₂ := by
    calc e₁ = m₁ e₁ e₁ := (h₁ e₁).1.symm
      _ = m₁ (m₂ e₂ e₁) (m₂ e₁ e₂) := by rw [(h₂ e₁).1, (h₂ e₁).2]
      _ = m₂ (m₁ e₂ e₁) (m₁ e₁ e₂) := hint e₂ e₁ e₁ e₂
      _ = m₂ e₂ e₂ := by rw [(h₁ e₂).2, (h₁ e₂).1]
      _ = e₂ := (h₂ e₂).1
  subst he
  have hmul : ∀ a b, m₁ a b = m₂ a b := by
    intro a b
    calc m₁ a b = m₁ (m₂ a e₁) (m₂ e₁ b) := by rw [(h₂ a).2, (h₂ b).1]
      _ = m₂ (m₁ a e₁) (m₁ e₁ b) := hint a e₁ e₁ b
      _ = m₂ a b := by rw [(h₁ a).2, (h₁ b).1]
  have hcomm : ∀ a b, m₁ a b = m₁ b a := by
    intro a b
    calc m₁ a b = m₁ (m₂ e₁ a) (m₂ b e₁) := by rw [(h₂ a).1, (h₂ b).2]
      _ = m₂ (m₁ e₁ b) (m₁ a e₁) := hint e₁ a b e₁
      _ = m₂ b a := by rw [(h₁ b).1, (h₁ a).2]
      _ = m₁ b a := (hmul b a).symm
  have hassoc : ∀ a b c, m₁ (m₁ a b) c = m₁ a (m₁ b c) := by
    intro a b c
    calc m₁ (m₁ a b) c = m₁ (m₂ a b) (m₂ e₁ c) := by rw [hmul a b, (h₂ c).1]
      _ = m₂ (m₁ a e₁) (m₁ b c) := hint a b e₁ c
      _ = m₂ a (m₁ b c) := by rw [(h₁ a).2]
      _ = m₁ a (m₁ b c) := (hmul a (m₁ b c)).symm
  exact ⟨rfl, funext fun a => funext fun b => hmul a b, hcomm, hassoc⟩
