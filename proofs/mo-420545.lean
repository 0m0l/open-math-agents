import OMAStatements.S_mo_420545

open OMA.S_mo_420545

theorem OMA.solution : type_of% @OMA.S_mo_420545.main := by
  intro H _ hem a b
  refine ⟨inf_compl_self a, compl_unique (compl_inf_self a) ((sup_comm _ _).trans (hem a)), ?_⟩
  refine le_antisymm ?_ compl_sup_le_himp
  calc
    a ⇨ b = (a ⇨ b) ⊓ (a ⊔ aᶜ) := by rw [hem a, inf_top_eq]
    _ = ((a ⇨ b) ⊓ a) ⊔ ((a ⇨ b) ⊓ aᶜ) := inf_sup_left _ _ _
    _ ≤ aᶜ ⊔ b := sup_le (himp_inf_le.trans le_sup_right) (inf_le_right.trans le_sup_left)
