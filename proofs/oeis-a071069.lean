import OMAStatements.S_oeis_a071069

open OMA.S_oeis_a071069 Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a071069.main) := fun h => by
  have := (h 23 (by norm_num)).1
  have : a 23 ≤ 63 := by
    rw [a, dif_pos (by norm_num)]
    exact (min'_le _ _ (mem_image_of_mem _ (by norm_num : 13537 ∈ Ioo (23 ^ 3) ((23 + 1) ^ 3)))).trans
      (min'_le _ _ (mem_image.2 ⟨568, by norm_num, by norm_num⟩))
  have : (a 23 : ℚ) ≤ 63 := by exact_mod_cast this
  linarith
