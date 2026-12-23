import OMAReductions.R_Erdos295_erdos_295_R1_H2_R1_H2_R1

-- Credit: @saques
/-!
The sum of at most N positive reciprocals of denominators at least N is at most one,
and is strictly smaller when one denominator exceeds N.
Credit @MBimrose for the parent reduction, PR 238591.
-/

theorem OMA.solution : OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R1.H1 := by
  intro N m a hN hm _ lower q z hq _ hqz heq
  have hNpos : 0 < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
  have hs : (∑ i, 1 / (a i : ℚ)) ≤ (m : ℚ) / (N : ℚ) := by
    calc
      (∑ i, 1 / (a i : ℚ)) ≤ ∑ _ : Fin m, 1 / (N : ℚ) := by
        apply Finset.sum_le_sum
        intro i _
        exact one_div_le_one_div_of_le hNpos (by exact_mod_cast lower i)
      _ = (m : ℚ) / (N : ℚ) := by simp [div_eq_mul_inv]
  have hqbound : 1 / (q : ℚ) ≤ 1 / (N : ℚ) :=
    one_div_le_one_div_of_le hNpos (by exact_mod_cast hq)
  have hzbound : 1 / (z : ℚ) < 1 / (N : ℚ) :=
    one_div_lt_one_div_of_lt hNpos (by exact_mod_cast lt_of_le_of_lt hq hqz)
  have hmn : (m : ℚ) + 2 ≤ (N : ℚ) := by exact_mod_cast hm
  have hupper : (m : ℚ) / (N : ℚ) + 1 / (N : ℚ) + 1 / (N : ℚ) ≤ 1 := by
    rw [← add_div, ← add_div]
    apply (div_le_one hNpos).mpr
    linarith
  linarith
