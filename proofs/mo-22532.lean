import OMAStatements.S_mo_22532

open OMA.S_mo_22532

private lemma change_single (c : ℝ) (w : Fin 6 → ℝ) :
    change (fun x y _ t => if x = 1 ∧ y = 0 ∧ t = 0 then c else 0) w = (w 0 * c) ^ 2 / 6 := by
  simp only [change, xSS, pooled, cells, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_six]
  norm_num [Fin.ext_iff]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_22532.main := by
  intro B
  let c : ℝ := max B 0 + 216
  have hc : 216 ≤ c := by dsimp [c]; linarith [le_max_right B 0]
  have hB : B ≤ c - 216 := by dsimp [c]; linarith [le_max_left B 0]
  refine ⟨fun x y _ t => if x = 1 ∧ y = 0 ∧ t = 0 then c else 0, ?_, ?_⟩ <;> rw [change_single]
  · norm_num [avg]; nlinarith
  · simp [contrast, mul_pow, Real.sq_sqrt zero_le_two]
    nlinarith
