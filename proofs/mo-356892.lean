import OMAStatements.S_mo_356892

open OMA.S_mo_356892 Filter Set
open scoped Topology

private lemma factor_pos (b : Bool) : 0 < factor b := by
  cases b <;> simp [factor] <;> norm_num

private lemma factor_le_half (b : Bool) : factor b ≤ 1 / 2 := by
  cases b <;> simp [factor] <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_356892.main := by
  intro choose r hr
  have hmem : ∀ n, run choose r n ∈ Icc 0 1 := by
    intro n
    induction n with
    | zero => exact hr
    | succ k ih =>
      refine ⟨mul_nonneg (factor_pos (choose k)).le ih.1, ?_⟩
      calc
        factor (choose k) * run choose r k ≤ (1 / 2 : ℝ) * 1 :=
          mul_le_mul (factor_le_half (choose k)) ih.2 ih.1 (by norm_num)
        _ ≤ 1 := by norm_num
  have hbound : ∀ n, run choose r n ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simpa [run] using hr.2
    | succ k ih =>
      calc
        run choose r (k + 1) = factor (choose k) * run choose r k := rfl
        _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
          mul_le_mul (factor_le_half (choose k)) ih (hmem k).1 (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) := by ring
  refine ⟨hmem, ?_, ?_⟩
  · exact squeeze_zero (fun n => (hmem n).1) hbound
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  · intro hr0 n
    induction n with
    | zero => exact hr0
    | succ k ih => exact mul_pos (factor_pos (choose k)) ih
