import OMAReductions.R_Erdos247_erdos_247_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos247_erdos_247_R1_H3_R1.H1 := by
  intro x hx
  unfold Irrational at hx
  obtain ⟨q, rfl⟩ := not_not.mp hx
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  refine ⟨1 / q.den, by positivity, ?_⟩
  intro m p hp
  rw [Rat.cast_def] at hp ⊢
  have ht : (0 : ℝ) < 2 ^ m := by positivity
  have h : (p : ℤ) * q.den < q.num * 2 ^ m := by
    exact_mod_cast (div_lt_div_iff₀ ht hd).mp hp
  have hu : (p : ℝ) * q.den + 1 ≤ (q.num : ℝ) * 2 ^ m := by
    exact_mod_cast Int.add_one_le_of_lt h
  field_simp
  linarith
