import OMAStatements.S_mo_369262

theorem OMA.solution : type_of% @OMA.S_mo_369262.main := by
  dsimp only
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · intro y; nlinarith [sq_nonneg y]
  · intro n
    simp [deriv_fun_pow, pow_succ]
    ring
  · intro C hC
    obtain ⟨n, hn⟩ := exists_nat_gt (C^2 + 1)
    have hp : ∀ n : ℕ, (1 : ℝ) + 2 * n ≤ (3 : ℝ)^n := by
      intro k; induction k with
      | zero => norm_num
      | succ k ih => simp only [pow_succ, Nat.cast_succ]; nlinarith
    have hs : (Real.sqrt ((n:ℝ)+1))^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
    have hm := mul_lt_mul_of_pos_right (show C^2 < (n:ℝ) by linarith) (show (0:ℝ) < n+1 by positivity)
    have hroot : C * Real.sqrt ((n:ℝ)+1) < 1 + 2*(n:ℝ) := by
      have hnon : 0 ≤ C * Real.sqrt ((n:ℝ)+1) := mul_nonneg hC.le (Real.sqrt_nonneg _)
      nlinarith [sq_nonneg (C * Real.sqrt ((n:ℝ)+1))]
    refine ⟨n, ?_⟩
    rw [abs_pow]; norm_num only [abs_neg, abs_of_pos (by norm_num : (0:ℝ)<3)]
    exact hroot.trans_le (hp n)