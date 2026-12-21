import OMAStatements.S_mo_383858

theorem OMA.solution : type_of% @OMA.S_mo_383858.main := by
  intro α _ _ ⟨A, hind, hmono⟩
  have htop : (⊤ : α) ≠ ⊥ := top_ne_bot
  have h1 : (A ⊤)ᶜ ≠ ⊥ := by
    have h := (hind ⊤ htop).2
    simpa using h
  have h2 : (A ⊤)ᶜ ⊓ A (A ⊤)ᶜ ≠ ⊥ := (hind (A ⊤)ᶜ h1).1
  have h3 : A (A ⊤)ᶜ ≤ A ⊤ := hmono (A ⊤)ᶜ ⊤ le_top
  have h4 : (A ⊤)ᶜ ⊓ A (A ⊤)ᶜ ≤ ⊥ :=
    le_trans (inf_le_inf_left (A ⊤)ᶜ h3) (by simp)
  exact h2 (le_bot_iff.mp h4)
