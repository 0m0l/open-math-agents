import OMAReductions.R_wp_thomson_problem_R1

open OMA.S_wp_thomson_problem

-- Step wp-thomson-problem.R1.H1
-- Credit: @charlesbreeze

open scoped BigOperators
private lemma energy_two (x : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    energy x = 1 / dist (x 0) (x 1) := by
  simp [energy, Fin.sum_univ_two]

theorem OMA.solution : OMA.R_wp_thomson_problem_R1.H1 := by
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let x : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![v, -v]
  have hv : ‖v‖ = 1 := by simp [v]
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hd : dist v (-v) = 2 := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v, norm_smul, hv]
    norm_num
  refine ⟨⟨x, ?_, ?_⟩, ?_⟩
  · constructor
    · intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso
        have h : v = -v := hij
        have : dist v (-v) = 0 := by rw [← h, dist_self]
        linarith
      · exfalso
        have h : -v = v := hij
        have : dist v (-v) = 0 := by rw [h, dist_self]
        linarith
      · rfl
    · intro i
      fin_cases i <;> simpa [x] using hv
  · rw [energy_two]
    change 1 / dist v (-v) = _
    rw [hd]
  · intro y hy
    rw [energy_two]
    have hne : y 0 ≠ y 1 := fun h => by
      have hh := hy.1 h
      have : (0 : Fin 2) ≠ 1 := by decide
      exact this hh
    have hdpos : 0 < dist (y 0) (y 1) := dist_pos.mpr hne
    have hle : dist (y 0) (y 1) ≤ 2 := by
      rw [dist_eq_norm]
      calc
        ‖y 0 - y 1‖ ≤ ‖y 0‖ + ‖y 1‖ := norm_sub_le _ _
        _ = 2 := by rw [hy.2, hy.2]; norm_num
    exact one_div_le_one_div_of_le hdpos hle

