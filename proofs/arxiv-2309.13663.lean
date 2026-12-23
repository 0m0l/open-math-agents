import OMAStatements.S_arxiv_2309_13663

open OMA.S_arxiv_2309_13663

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2309_13663.main) := by
  intro h
  have he := h 1 2 (by norm_num) (by norm_num)
  have hu : sSup ((fun z : ℝ => (1 / 3) * ((2 : ℝ) ^ 2 + 2 * 1 + 1 ^ 2 - 1 * 2 * (1 + 2) / z - z ^ 2)) '' Set.Ioo 1 2) ≤ 1 := by
    apply csSup_le
    · exact ⟨_, ⟨(3 : ℝ) / 2, by constructor <;> norm_num, rfl⟩⟩
    · rintro y ⟨z, hz, rfl⟩
      have hz1 : 1 < z := hz.1
      have hz2 : z < 2 := hz.2
      have hz0 : 0 < z := by linarith
      have hd : 3 ≤ (6 : ℝ) / z := (le_div_iff₀ hz0).2 (by linarith)
      have hs : 1 ≤ z ^ 2 := by nlinarith [sq_nonneg (z - 1)]
      norm_num
      linarith
  have hp : (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ 3 := by
    exact le_of_lt (by simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (x := (3 : ℝ)) (y := (2 : ℝ) / 3) (z := (1 : ℝ)) (by norm_num) (by norm_num))
  rw [he] at hu
  norm_num at hu
  linarith
