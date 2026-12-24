import OMAStatements.S_mo_225395

open OMA.S_mo_225395

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225395.main) := by
  intro h
  have hε : (3 / 4 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  obtain ⟨N, hN⟩ := h _ _ hε hε
  obtain ⟨_, _, _, ⟨_, _, lo, hi, _⟩, _⟩ :=
    hN (2 * (N + 8)) (by omega) (by omega) ⟨N + 8, by omega⟩
  linarith
