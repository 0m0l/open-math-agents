import OMAStatements.S_mo_420545

open OMA.S_mo_420545

theorem OMA.solution : type_of% @OMA.S_mo_420545.main := by
  intro H _ hlem a b
  refine ⟨inf_compl_eq_bot, ?_, ?_⟩
  · apply le_antisymm _ le_compl_compl
    calc aᶜᶜ = aᶜᶜ ⊓ ⊤ := (inf_top_eq aᶜᶜ).symm
      _ = aᶜᶜ ⊓ (a ⊔ aᶜ) := by rw [hlem a]
      _ = (aᶜᶜ ⊓ a) ⊔ (aᶜᶜ ⊓ aᶜ) := inf_sup_left aᶜᶜ a aᶜ
      _ = (aᶜᶜ ⊓ a) ⊔ ⊥ := by rw [inf_comm aᶜᶜ aᶜ, inf_compl_eq_bot]
      _ = aᶜᶜ ⊓ a := sup_bot_eq _
      _ ≤ a := inf_le_right
  · apply le_antisymm
    · calc a ⇨ b = (a ⇨ b) ⊓ ⊤ := (inf_top_eq _).symm
        _ = (a ⇨ b) ⊓ (a ⊔ aᶜ) := by rw [hlem a]
        _ = ((a ⇨ b) ⊓ a) ⊔ ((a ⇨ b) ⊓ aᶜ) := inf_sup_left _ a aᶜ
        _ ≤ b ⊔ aᶜ := sup_le_sup (by rw [inf_comm]; exact inf_himp_le) inf_le_right
        _ = aᶜ ⊔ b := sup_comm b aᶜ
    · rw [le_himp_iff, inf_sup_right, inf_comm aᶜ a, inf_compl_eq_bot, bot_sup_eq]
      exact inf_le_left
