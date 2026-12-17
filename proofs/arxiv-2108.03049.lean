import OMAStatements.S_arxiv_2108_03049

open Module

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_03049.main := by
  intro F _ m G _ b
  obtain ⟨k, o, hko, bO, bG, a, hsnf⟩ := G.exists_smith_normal_form_of_le b ⊤ le_top
  let eO : Basis (Fin o) ℤ F := bO.map (LinearEquiv.ofTop (⊤ : Submodule ℤ F) rfl)
  have ho : o = m := by
    have hcard := Fintype.card_eq.mpr ⟨eO.indexEquiv b⟩
    simpa using hcard
  subst ho
  let s : Fin k → ℤˣ := fun i => if 0 ≤ a i then 1 else -1
  let g : Basis (Fin k) ℤ G := bG.unitsSMul s
  let d : Fin k → ℕ := fun i => (a i).natAbs
  refine ⟨k, hko, eO, g, d, ?_, ?_⟩
  · intro i
    have ha_ne : a i ≠ 0 := by
      intro h0
      have hbGi : (bG i : F) = 0 := by
        rw [hsnf i, h0, zero_smul]
      have hG0 : bG i = 0 := Subtype.ext hbGi
      exact bG.ne_zero i hG0
    exact Int.natAbs_pos.mpr ha_ne
  · intro i
    have hg_coe : (g i : F) = (s i : ℤ) • (bG i : F) := by
      simp [g, Basis.unitsSMul_apply, Units.smul_def]
    rw [hg_coe, hsnf i, smul_smul]
    have heO : (bO (Fin.castLE hko i) : F) = eO (Fin.castLE hko i) := rfl
    rw [heO]
    congr 1
    dsimp [s, d]
    split_ifs with h
    · simp only [Units.val_one, one_mul]
      exact (Int.natAbs_of_nonneg h).symm
    · simp only [Units.val_neg, Units.val_one, neg_mul, one_mul]
      omega
