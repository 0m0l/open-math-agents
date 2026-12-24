import OMAStatements.S_mo_328103

theorem OMA.solution : type_of% @OMA.S_mo_328103.main := by
  intro A _ a hne
  have hsub : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      Real.log ‖a ^ (m + n)‖ ≤ Real.log ‖a ^ m‖ + Real.log ‖a ^ n‖ := by
    intro m n hm hn
    have hpos_mn : 0 < ‖a ^ (m + n)‖ := norm_pos_iff.mpr (hne (m + n) (by omega))
    have hpos_m : 0 < ‖a ^ m‖ := norm_pos_iff.mpr (hne m hm)
    have hpos_n : 0 < ‖a ^ n‖ := norm_pos_iff.mpr (hne n hn)
    have hmul : ‖a ^ (m + n)‖ ≤ ‖a ^ m‖ * ‖a ^ n‖ := by
      rw [pow_add]
      exact norm_mul_le _ _
    calc Real.log ‖a ^ (m + n)‖
        ≤ Real.log (‖a ^ m‖ * ‖a ^ n‖) := Real.log_le_log hpos_mn hmul
      _ = Real.log ‖a ^ m‖ + Real.log ‖a ^ n‖ :=
            Real.log_mul hpos_m.ne' hpos_n.ne'
  refine ⟨hsub, ?_⟩
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have h1 := hsub k 1 hk1 le_rfl
      have h2 := ih hk1
      simp only [pow_one] at h1
      push_cast
      linarith
