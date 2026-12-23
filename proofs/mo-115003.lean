import OMAStatements.S_mo_115003

open OMA.S_mo_115003

theorem OMA.solution : type_of% @OMA.S_mo_115003.main := by
  intro a r hr hr1 hstep
  have bound : ∀ n : ℕ, |a n| ≤ r ^ n * |a 0| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        |a (n + 1)| ≤ r * |a n| := hstep n
        _ ≤ r * (r ^ n * |a 0|) := mul_le_mul_of_nonneg_left ih hr
        _ = r ^ (n + 1) * |a 0| := by rw [pow_succ']; ac_rfl
  refine ⟨bound, squeeze_zero_norm (a := fun n => r ^ n * |a 0|) (fun n => ?_) ?_⟩
  · simpa only [Real.norm_eq_abs] using bound n
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).mul_const |a 0|
