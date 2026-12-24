import OMAStatements.S_mo_106920

theorem OMA.solution : type_of% @OMA.S_mo_106920.main := by
  open OMA.S_mo_106920 in
  have hw (a m : ℝ) : irlsWeight (· ^ 4) a m = 4 * (a - m) ^ 2 := by
    rw [irlsWeight, show deriv (fun r : ℝ => r ^ 4) |a - m| = 4 * |a - m| ^ 3 by simp, ← sq_abs (a - m)]
    by_cases h : |a - m| = 0
    · simp [h]
    · field_simp [h]
  refine ⟨(· ^ 4), Even.convexOn_pow (by decide), differentiable_pow 4,
    fun _ h _ _ b => pow_le_pow_left₀ h b 4, ![-1, 1], fun m hrec h0 hcrit => ?_⟩
  have hs (k : ℕ) : m (k + 1) = -2 * m k / (1 + m k ^ 2) := by
    rw [hrec k, irlsStep, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hw, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_eq_div_iff (by nlinarith) (by positivity)]
    ring
  have hall (k : ℕ) : m k ≠ 0 ∧ m k ≠ 1 ∧ m k ≠ -1 := by
    induction k with
    | zero => exact ⟨fun h => hcrit (by simp [Fin.sum_univ_two, hw, h]), by simpa using h0 1, by simpa using h0 0⟩
    | succ k ih =>
      obtain ⟨a, b, c⟩ := ih
      rw [hs]
      have hp : (1 + m k ^ 2 : ℝ) ≠ 0 := by positivity
      exact ⟨fun h => a (by rcases div_eq_zero_iff.mp h with h | h <;> [linarith; exact (hp h).elim]),
        fun h => c (by rw [div_eq_iff hp] at h; nlinarith),
        fun h => b (by rw [div_eq_iff hp] at h; nlinarith)⟩
  refine ⟨fun k i => by
    rw [hw]; fin_cases i
    · exact mul_pos (by norm_num) (sq_pos_of_ne_zero fun h => (hall k).2.2 (by simp at h; linarith))
    · exact mul_pos (by norm_num) (sq_pos_of_ne_zero fun h => (hall k).2.1 (by simp at h; linarith)),
    fun ⟨L, hL⟩ => ?_⟩
  have hL1 := hL.comp (Filter.tendsto_add_atTop_nat 1)
  have hle : L * L ≤ 0 := le_of_tendsto' (hL.mul hL1) fun k => by
    dsimp; rw [hs, mul_div_assoc']
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (m k)]) (by positivity)
  have hs1 (k : ℕ) : m (k + 1) ^ 2 ≤ 1 := by
    rw [hs, div_pow, div_le_one (by positivity)]; nlinarith [sq_nonneg (1 - m k ^ 2)]
  have hlow (k : ℕ) : m 1 ^ 2 ≤ m (k + 1) ^ 2 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      refine ih.trans ?_
      rw [hs (k + 1), div_pow, le_div_iff₀ (by positivity)]
      have h4 : (1 + m (k + 1) ^ 2) ^ 2 ≤ 4 := by nlinarith [hs1 k, sq_nonneg (m (k + 1))]
      nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (m (k + 1)))]
  have hge := ge_of_tendsto' (hL1.pow 2) hlow
  exact (hall 1).1 (by nlinarith)
