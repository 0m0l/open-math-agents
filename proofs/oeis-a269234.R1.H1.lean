-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_oeis_a269234_R1
/-! Compare the logarithms pointwise and squeeze the proportions of successful indices. -/

open OMA.S_oeis_a269234 Filter

private theorem log_bound (k : ℕ) : (Nat.log 3 k : ℝ) ≤ Real.log k := by
  by_cases hk : k = 0
  · simp [hk]
  have hp : (3 : ℝ) ^ Nat.log 3 k ≤ k := by exact_mod_cast Nat.pow_log_le_self 3 hk
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hl
  have h3 : 1 ≤ Real.log 3 := (Real.le_log_iff_exp_le (by norm_num)).2
    (le_trans Real.exp_one_lt_d9.le (by norm_num))
  calc
    _ = (Nat.log 3 k : ℝ) * 1 := (mul_one _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left h3 (by positivity)).trans hl

theorem OMA.solution : OMA.R_oeis_a269234_R1.H1 := by
  intro h
  let S (N : ℕ) := {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ a n < 4 * Nat.log 3 (e n) ^ 2}
  let T (N : ℕ) := {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (a n : ℝ) < 4 * Real.log (e n) ^ 2}
  have ht (N : ℕ) : T N ⊆ Set.Icc 1 N := fun _ hn => ⟨hn.1, hn.2.1⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards with N
    apply div_le_div_of_nonneg_right _ (by positivity)
    change ((S N).ncard : ℝ) ≤ (T N).ncard
    apply Nat.cast_le.mpr
    apply Set.ncard_le_ncard _ ((Set.finite_Icc 1 N).subset (ht N))
    intro n hn
    refine ⟨hn.1, hn.2.1, ?_⟩
    have ha : (a n : ℝ) < 4 * (Nat.log 3 (e n) : ℝ) ^ 2 := by exact_mod_cast hn.2.2
    exact ha.trans_le (by gcongr; exact log_bound _)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    change ((T N).ncard : ℝ) / N ≤ 1
    apply (div_le_iff₀ (by exact_mod_cast (show 0 < N by omega))).2
    rw [one_mul]
    exact_mod_cast (show (T N).ncard ≤ N by
      simpa using Set.ncard_le_ncard (ht N) (Set.finite_Icc 1 N))
