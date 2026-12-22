import OMAStatements.S_mo_429258

theorem OMA.solution : type_of% @OMA.S_mo_429258.main := by
  intro h
  have hx := h 1 (fun n => ?_)
  · exact not_irrational_one hx
  obtain ⟨j, k, hk, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le Real.pi (Nat.factorial_pos n)
  have hne : (k : ℝ) * Real.pi - j ≠ 0 :=
    ((irrational_pi.intCast_mul (by omega : k ≠ 0)).sub_intCast j).ne_zero
  have hN : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hlt : 1 / ((n.factorial : ℝ) + 1) < 1 / (n.factorial : ℝ) :=
    one_div_lt_one_div_of_lt hN (by linarith)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [abs_of_neg hneg] at hjk
    refine ⟨-k, j, ?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith
  · rw [abs_of_pos hpos] at hjk
    refine ⟨k, -j, ?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith
