import OMAStatements.S_mo_497927

open OMA.S_mo_497927

theorem OMA.solution : type_of% @OMA.S_mo_497927.main := by
  have h10 : (0 : ℝ) ≤ (10 : ℝ) ^ 19 := by norm_num
  have hpsi0 : 0 ≤ chebyshevPsi ((10 : ℝ) ^ 19) :=
    Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  refine ⟨chebyshevPsi ((10 : ℝ) ^ 19) + (10 : ℝ) ^ 19 + 1, by linarith, ?_⟩
  intro x hx0 hx1
  rcases lt_or_ge x 1 with hx | hx
  · have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
    have hpsi : chebyshevPsi x = 0 := by
      rw [chebyshevPsi, hfl]
      exact Finset.sum_eq_zero fun n hn => by
        rw [Finset.mem_Iic, Nat.le_zero] at hn
        rw [hn, ArithmeticFunction.map_zero]
    have hsq : Real.sqrt x ≤ 1 := by
      calc Real.sqrt x ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hx.le
        _ = 1 := Real.sqrt_one
    have hsq0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    rw [hpsi, zero_sub, abs_neg, abs_of_nonneg hx0]
    have hmul := mul_le_mul_of_nonneg_right
      (show Real.sqrt x ≤ chebyshevPsi ((10 : ℝ) ^ 19) + (10 : ℝ) ^ 19 + 1 by linarith) hsq0
    rwa [Real.mul_self_sqrt hx0] at hmul
  · have hsq : 1 ≤ Real.sqrt x := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    have hpsi_nonneg : 0 ≤ chebyshevPsi x :=
      Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hpsi_le : chebyshevPsi x ≤ chebyshevPsi ((10 : ℝ) ^ 19) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Iic_subset_Iic.mpr (Nat.floor_mono hx1))
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have habs : |chebyshevPsi x - x| ≤ chebyshevPsi ((10 : ℝ) ^ 19) + (10 : ℝ) ^ 19 := by
      rw [abs_le]
      constructor <;> linarith
    calc |chebyshevPsi x - x|
        ≤ chebyshevPsi ((10 : ℝ) ^ 19) + (10 : ℝ) ^ 19 + 1 := by linarith
      _ = (chebyshevPsi ((10 : ℝ) ^ 19) + (10 : ℝ) ^ 19 + 1) * 1 := (mul_one _).symm
      _ ≤ (chebyshevPsi ((10 : ℝ) ^ 19) + (10 : ℝ) ^ 19 + 1) * Real.sqrt x :=
          mul_le_mul_of_nonneg_left hsq (by linarith)
