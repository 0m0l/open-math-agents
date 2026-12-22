import OMAReductions.R_Erdos912_erdos_912_R1_H2_R1

/-!
# Convergence from the cleared-denominator estimate in Erdős 912

Beyond index two the normalizing factors are positive. Dividing the assumed
estimate by their product bounds the distance between normalized terms by
the reciprocal of any prescribed positive integer. Completeness gives the limit.
-/

-- Step Erdos912.erdos_912.R1.H2.R1.H1
-- Credit: @deepqntm

theorem OMA.solution : OMA.R_Erdos912_erdos_912_R1_H2_R1.H1 := by
  intro bound
  let g (n : ℕ) : ℝ := ((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ)
  have positive (n : ℕ) (hn : 2 ≤ n) : 0 < g n := by
    have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    exact Real.rpow_pos_of_pos (div_pos (by linarith) (Real.log_pos hn')) _
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.2
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN, h⟩ := bound (k + 1) (by omega)
  refine ⟨N, fun n hn => ?_⟩
  have hp := positive N hN
  have hq := positive n (hN.trans hn)
  have cross := h N n le_rfl hn
  change ((k + 1 : ℕ) : ℝ) * |(Erdos912.h N : ℝ) * g n - (Erdos912.h n : ℝ) * g N|
    ≤ g N * g n at cross
  change dist ((Erdos912.h n : ℝ) / g n) ((Erdos912.h N : ℝ) / g N) < ε
  rw [dist_comm, Real.dist_eq, div_sub_div _ _ hp.ne' hq.ne', abs_div, abs_of_pos (mul_pos hp hq)]
  apply lt_of_le_of_lt _ hk
  apply (div_le_div_iff₀ (mul_pos hp hq) (by positivity)).2
  simpa only [Nat.cast_succ, one_mul, mul_one, mul_comm] using cross
