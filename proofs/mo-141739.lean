import OMAStatements.S_mo_141739

open Complex MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_141739.main := by
  intro m
  have hEq : (∫ t : ℝ in 0..(2 * Real.pi), (2 * cos (t : ℂ)) ^ m) =
      circleIntegral (fun z => (1 + z ^ 2) ^ m / z ^ (m + 1)) 0 1 / I := by
    rw [eq_div_iff I_ne_zero, circleIntegral, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [deriv_circleMap, circleMap_zero, ofReal_one, one_mul, smul_eq_mul,
      two_cos, neg_mul, exp_neg]
    set z := exp ((t : ℂ) * I)
    have hz : z ≠ 0 := exp_ne_zero _
    have hc : z + z⁻¹ = (1 + z ^ 2) / z := by field_simp; ring
    rw [hc, div_pow, pow_succ]; field_simp; ring
  refine ⟨by fun_prop, ⟨fun z => (1 + z ^ 2) ^ m, by fun_prop, by simp, fun z hz => by field_simp⟩,
    hEq, ?_⟩
  rw [← hEq]
  have hexp (t : ℝ) : (2 * cos (t : ℂ)) ^ m =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * exp (((2 * (k : ℤ) - m : ℤ) : ℂ) * I * t) := by
    rw [two_cos, add_pow]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, mul_comm]
    congr 2
    rw [Nat.cast_sub hkm]; push_cast; ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  have hI (n : ℤ) : (∫ t : ℝ in 0..(2 * Real.pi), exp ((n : ℂ) * I * t)) =
      if n = 0 then (2 * (Real.pi : ℂ)) else 0 := by
    split_ifs with h
    · simp [h]
    · have hc : (n : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 h) I_ne_zero
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => exp ((n : ℂ) * I * t) / ((n : ℂ) * I))
        (fun t _ => by
          simpa [mul_div_cancel_right₀ _ hc] using
            ((Complex.ofRealCLM.hasDerivAt.const_mul ((n : ℂ) * I)).cexp).div_const ((n : ℂ) * I))
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have h2 : exp ((n : ℂ) * I * (2 * Real.pi : ℝ)) = 1 := by
        rw [show (n : ℂ) * I * (2 * Real.pi : ℝ) = n * (2 * Real.pi * I) by push_cast; ring,
          exp_int_mul, exp_two_pi_mul_I, one_zpow]
      rw [h2]; simp
  simp_rw [intervalIntegral.integral_const_mul, hI]
  split_ifs with h
  · rw [Finset.sum_eq_single (m / 2)]
    · rw [if_pos (by omega : 2 * ((m / 2 : ℕ) : ℤ) - m = 0)]; ring
    · intro k _ hk; rw [if_neg (by omega : 2 * (k : ℤ) - m ≠ 0), mul_zero]
    · intro hm; exact (hm (Finset.mem_range.2 (by omega))).elim
  · exact Finset.sum_eq_zero fun k _ => by rw [if_neg (by omega : 2 * (k : ℤ) - m ≠ 0), mul_zero]
