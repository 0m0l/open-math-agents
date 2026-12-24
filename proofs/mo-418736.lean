import OMAStatements.S_mo_418736

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418736.main) := by
  rintro ⟨A, _, _, N₁, N₂, -, h1, h2, h⟩
  have hx : ((3 / 2 : ℂ) • (1 : A)) - 1 = (1 / 2 : ℂ) • (1 : A) := by
    rw [show (1 / 2 : ℂ) = 3 / 2 - 1 by norm_num, sub_smul, one_smul]
  have small (N : AlgebraNorm ℂ A) (hn : N 1 = 1) : N (((3 / 2 : ℂ) • (1 : A)) - 1) < 1 := by
    rw [hx, map_smul_eq_mul, hn]
    norm_num
  obtain ⟨α, -, hα, he⟩ := h _ (small N₁ h1) (small N₂ h2)
  have := congrArg N₁ he
  norm_num [map_smul_eq_mul, h1] at this
  linarith
