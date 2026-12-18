import OMAReductions.R_Buchi_buchi_problem_R1

-- Step Buchi.buchi_problem.R1.H1: hypothesis H1 of reduction Buchi.buchi_problem.R1
-- Credit: @JieMing-0625
-- H1 := ∃ M : ℕ, 2 ≤ M ∧ ∀ x a : ℤ, 0 < x → 0 < a →     ¬ (∀ n ∈ Finset.range M, IsSquare ((x + (n : ℤ)) ^ 2 + a))

theorem OMA.solution : OMA.R_Buchi_buchi_problem_R1.H1 := by
  refine ⟨2, by norm_num, ?_⟩
  intro x a hx ha hall
  obtain ⟨u, hu⟩ := hall 0 (by simp)
  obtain ⟨v, hv⟩ := hall 1 (by simp)
  simp only [Nat.cast_zero, add_zero] at hu
  simp only [Nat.cast_one] at hv
  set U : ℤ := |u| with hUdef
  set V : ℤ := |v| with hVdef
  have hU0 : 0 ≤ U := abs_nonneg u
  have hV0 : 0 ≤ V := abs_nonneg v
  have hU : U * U = x ^ 2 + a := by rw [hUdef, abs_mul_abs_self, ← hu]
  have hV : V * V = (x + 1) ^ 2 + a := by rw [hVdef, abs_mul_abs_self, ← hv]
  have hUp : 0 < U := by
    rcases lt_or_eq_of_le hU0 with h | h
    · exact h
    · exfalso
      rw [← h] at hU
      nlinarith [sq_nonneg x]
  have hVp : 0 < V := by
    rcases lt_or_eq_of_le hV0 with h | h
    · exact h
    · exfalso
      rw [← h] at hV
      nlinarith [sq_nonneg (x + 1)]
  have hlt : U * U < V * V := by nlinarith
  have hUV : U < V := by
    rcases lt_trichotomy U V with h | h | h
    · exact h
    · exfalso
      rw [h] at hlt
      linarith
    · exfalso
      have hle := mul_self_le_mul_self hV0 (le_of_lt h)
      linarith
  have hDS : (V - U) * (V + U) = 2 * x + 1 := by
    have hid : (V - U) * (V + U) = V * V - U * U := by ring
    rw [hid, hV, hU]
    ring
  have hD1 : 1 ≤ V - U := by linarith
  have hS : 0 < V + U := by linarith
  have hSle : V + U ≤ 2 * x + 1 := by
    have h1 : (1 : ℤ) * (V + U) ≤ (V - U) * (V + U) :=
      mul_le_mul_of_nonneg_right hD1 (le_of_lt hS)
    linarith
  have hUx : U ≤ x := by linarith
  have hsq : U * U ≤ x * x := mul_self_le_mul_self hU0 hUx
  have hxx : x * x = x ^ 2 := by ring
  linarith [hU, hsq, hxx, ha]