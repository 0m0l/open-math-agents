import OMAStatements.S_mo_417131

theorem OMA.solution : type_of% @OMA.S_mo_417131.main := by
  rintro ⟨V, hcont, hdeck, hfst, hnorm⟩
  let g : ℝ → ℝ := fun x => (V (x, 0)).2
  have hg_cont : Continuous g := continuous_snd.comp (hcont.comp (continuous_id.prodMk continuous_const))
  have hg_sq : ∀ x, g x ^ 2 = 1 := by
    intro x
    have h1 := hfst (x, 0)
    have h2 := hnorm (x, 0)
    dsimp [g]
    rw [h1] at h2
    simpa using h2
  have hg_one : g 1 = -g 0 := by
    have h := hdeck (0, 0)
    have hd : OMA.S_mo_417131.deck (0, 0) = (1, 0) := by
      simp [OMA.S_mo_417131.deck]
    rw [hd] at h
    have h2 := congrArg Prod.snd h
    simpa [g, OMA.S_mo_417131.linearPart] using h2
  have h0_mem : (0 : ℝ) ∈ Set.uIcc (g 0) (g 1) := by
    rw [hg_one]
    rcases sq_eq_one_iff.mp (hg_sq 0) with h | h <;> rw [h] <;> simp [Set.uIcc]
  obtain ⟨c, -, hc⟩ := intermediate_value_uIcc hg_cont.continuousOn h0_mem
  have hc_sq := hg_sq c
  rw [hc] at hc_sq
  norm_num at hc_sq
