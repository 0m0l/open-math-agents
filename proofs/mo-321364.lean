import OMAStatements.S_mo_321364

open OMA.S_mo_321364

theorem OMA.solution : type_of% @OMA.S_mo_321364.main := by
  intro m k p hp hsum
  have hrow_nonneg : ∀ i : Fin m, 0 ≤ ∑ j : Fin k, p i j :=
    fun i => Finset.sum_nonneg fun j _ => hp i j
  have hcol_nonneg : ∀ j : Fin k, 0 ≤ ∑ i : Fin m, p i j :=
    fun j => Finset.sum_nonneg fun i _ => hp i j
  constructor
  · -- Non-negativity: 0 ≤ binnedMutualInfo p
    have hterm : ∀ i : Fin m, ∀ j : Fin k,
        p i j - (∑ j' : Fin k, p i j') * (∑ i' : Fin m, p i' j) ≤
        p i j * Real.log (p i j / ((∑ j' : Fin k, p i j') * (∑ i' : Fin m, p i' j))) := by
      intro i j
      rcases eq_or_lt_of_le (hp i j) with h0 | hpos
      · rw [← h0, zero_mul, zero_sub]
        exact neg_nonpos.mpr (mul_nonneg (hrow_nonneg i) (hcol_nonneg j))
      · have hrow_pos : 0 < ∑ j' : Fin k, p i j' :=
          lt_of_lt_of_le hpos (Finset.single_le_sum (fun j' _ => hp i j') (Finset.mem_univ j))
        have hcol_pos : 0 < ∑ i' : Fin m, p i' j :=
          lt_of_lt_of_le hpos (Finset.single_le_sum (fun i' _ => hp i' j) (Finset.mem_univ i))
        have hprod_pos : 0 < (∑ j' : Fin k, p i j') * (∑ i' : Fin m, p i' j) :=
          mul_pos hrow_pos hcol_pos
        have hlog := Real.log_le_sub_one_of_pos (div_pos hprod_pos hpos)
        have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
        have h1 : p i j * (((∑ j' : Fin k, p i j') * (∑ i' : Fin m, p i' j)) / p i j - 1) =
            (∑ j' : Fin k, p i j') * (∑ i' : Fin m, p i' j) - p i j := by
          field_simp [hpos.ne']
        have h2 : Real.log (((∑ j' : Fin k, p i j') * (∑ i' : Fin m, p i' j)) / p i j) =
            -Real.log (p i j / ((∑ j' : Fin k, p i j') * (∑ i' : Fin m, p i' j))) := by
          rw [Real.log_div hprod_pos.ne' hpos.ne', Real.log_div hpos.ne' hprod_pos.ne', neg_sub]
        rw [h1, h2, mul_neg] at hmul
        linarith
    have hsum_le : ∑ i : Fin m, ∑ j : Fin k,
        (p i j - (∑ j' : Fin k, p i j') * (∑ i' : Fin m, p i' j)) ≤ binnedMutualInfo p :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    have hprod_sum : (∑ i : Fin m, ∑ j : Fin k,
        (∑ j' : Fin k, p i j') * (∑ i' : Fin m, p i' j)) = 1 := by
      calc ∑ i : Fin m, ∑ j : Fin k, (∑ j' : Fin k, p i j') * (∑ i' : Fin m, p i' j)
          = (∑ i : Fin m, ∑ j' : Fin k, p i j') * (∑ j : Fin k, ∑ i' : Fin m, p i' j) := by
              rw [Finset.sum_mul_sum]
        _ = 1 * 1 := by
              rw [hsum, Finset.sum_comm, hsum]
        _ = 1 := mul_one 1
    have hzero : (∑ i : Fin m, ∑ j : Fin k,
        (p i j - (∑ j' : Fin k, p i j') * (∑ i' : Fin m, p i' j))) = 0 := by
      simp only [Finset.sum_sub_distrib, hsum, hprod_sum, sub_self]
    linarith
  · -- Upper bound: binnedMutualInfo p ≤ discreteEntropy p
    have hterm : ∀ i : Fin m, ∀ j : Fin k,
        p i j * Real.log (p i j / ((∑ j' : Fin k, p i j') * (∑ i' : Fin m, p i' j))) ≤
        -(p i j * Real.log (∑ i' : Fin m, p i' j)) := by
      intro i j
      rcases eq_or_lt_of_le (hp i j) with h0 | hpos
      · simp [← h0]
      · have hle_row : p i j ≤ ∑ j' : Fin k, p i j' :=
          Finset.single_le_sum (fun j' _ => hp i j') (Finset.mem_univ j)
        have hrow_pos : 0 < ∑ j' : Fin k, p i j' := lt_of_lt_of_le hpos hle_row
        have hcol_pos : 0 < ∑ i' : Fin m, p i' j :=
          lt_of_lt_of_le hpos (Finset.single_le_sum (fun i' _ => hp i' j) (Finset.mem_univ i))
        have hdiv_le : p i j / (∑ j' : Fin k, p i j') ≤ 1 :=
          (div_le_one hrow_pos).mpr hle_row
        have hlog_nonpos : Real.log (p i j / (∑ j' : Fin k, p i j')) ≤ 0 :=
          Real.log_nonpos (div_nonneg hpos.le hrow_pos.le) hdiv_le
        have hlog_eq :
            Real.log (p i j / ((∑ j' : Fin k, p i j') * (∑ i' : Fin m, p i' j))) =
            Real.log (p i j / (∑ j' : Fin k, p i j')) - Real.log (∑ i' : Fin m, p i' j) := by
          rw [← div_div, Real.log_div (div_pos hpos hrow_pos).ne' hcol_pos.ne']
        rw [hlog_eq, mul_sub]
        have hmul_nonpos : p i j * Real.log (p i j / (∑ j' : Fin k, p i j')) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hpos.le hlog_nonpos
        linarith
    calc binnedMutualInfo p
        ≤ ∑ i : Fin m, ∑ j : Fin k, -(p i j * Real.log (∑ i' : Fin m, p i' j)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = -∑ j : Fin k, ∑ i : Fin m, p i j * Real.log (∑ i' : Fin m, p i' j) := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_neg_distrib]
      _ = discreteEntropy p := by
          unfold discreteEntropy
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul]
