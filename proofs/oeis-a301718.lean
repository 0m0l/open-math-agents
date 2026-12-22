import OMAStatements.S_oeis_a301718

open OMA.S_oeis_a301718 Filter

theorem OMA.solution : type_of% @OMA.S_oeis_a301718.main := by
  have S n : shell (n + 6) = shell (n + 1) + 28 := by
    induction n with
    | zero => rfl
    | succ n ih => change _ = shell (n + 2) + _; rw [shell, ih]; omega
  have B n : 28 * n ≤ 5 * shell n + 5 ∧ 5 * shell n ≤ 28 * n + 5 := by
    induction n using Nat.strong_induction_on with | h n ih =>
    match n, ih with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide
    | k + 6, ih => rw [S]; have := ih (k + 1) (by omega); omega
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (tendsto_const_div_atTop_nhds_zero_nat 1))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ⟨l, u⟩ := B n
  rify at *
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> field_simp <;> linarith
