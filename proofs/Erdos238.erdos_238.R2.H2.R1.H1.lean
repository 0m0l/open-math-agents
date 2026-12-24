import OMAReductions.R_Erdos238_erdos_238_R2_H2_R1

/-! A bound on the indexed prime from Chebyshev’s lower estimate. -/

theorem OMA.solution : OMA.R_Erdos238_erdos_238_R2_H2_R1.H1 := by
  intro A
  refine ⟨max A 10, fun n hn => ?_⟩
  obtain ⟨ha, hten⟩ := max_le_iff.mp hn
  have growth : 8 * n ^ 2 ≤ 2 ^ n := by
    clear ha hn
    induction n, hten using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ 2 k]
      nlinarith
  have bound : (2 ^ n + A * n) * (2 * n) + (2 * n + 1) < 2 ^ (2 * n) := by
    rw [pow_mul']
    have h₁ : A * n ≤ 2 ^ n := by nlinarith
    have h₂ : 4 * n + 1 ≤ 2 ^ n := by nlinarith
    nlinarith [Nat.mul_le_mul_right (2 * n) h₁, Nat.mul_le_mul_right (2 ^ n) h₂]
  have hp : 2 ^ n + A * n < Nat.primeCounting (2 ^ (2 * n)) := by
    suffices ((2 ^ n + A * n : ℕ) : ℝ) < (Nat.primeCounting (2 ^ (2 * n)) : ℝ) by
      exact_mod_cast this
    apply lt_of_lt_of_le _ (Chebyshev.pi_ge _)
    push_cast
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hx : (1 : ℝ) < 2 ^ (2 * n) :=
      one_lt_pow₀ (by norm_num) (by omega)
    rw [lt_div_iff₀ (Real.log_pos hx), Real.log_pow]
    have hu := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ (2 * n) + 1)
      (show (2 : ℝ) ^ (2 * n) + 1 ≤ 2 ^ (2 * n + 1) by rw [pow_succ]; linarith)
    rw [Real.log_pow] at hu
    have hb := mul_lt_mul_of_pos_right (Nat.cast_lt (α := ℝ) |>.mpr bound) hl
    push_cast at hu hb ⊢
    linarith
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count hp)
