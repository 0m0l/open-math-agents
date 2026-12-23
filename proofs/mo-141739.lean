import OMAStatements.S_mo_141739

open Complex MeasureTheory Polynomial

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
  let p : ℂ[X] := expand ℂ 2 ((1 + X) ^ m)
  have he (z : ℂ) : p.eval z = (1 + z ^ 2) ^ m := by simp [p]
  have hd (j : ℕ) (q : ℂ[X]) : iteratedDeriv j q.eval = (derivative^[j] q).eval := by
    induction j generalizing q with
    | zero => simp
    | succ j ih =>
      rw [iteratedDeriv_succ', show deriv q.eval = q.derivative.eval from funext fun _ => q.deriv,
        ih, Function.iterate_succ_apply]
  rw [show (fun z : ℂ => (1 + z ^ 2) ^ m / z ^ (m + 1)) =
      (fun z => (1 / (z - 0) ^ (m + 1)) • p.eval z) by
    funext z; rw [he]; simp [div_eq_mul_inv, mul_comm]]
  rw [p.differentiable.differentiableOn.circleIntegral_one_div_sub_center_pow_smul
    (by norm_num : 0 < (1 : ℝ)) m, hd]
  simp only [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul, smul_eq_mul, p,
    coeff_expand (by decide : 0 < 2), coeff_one_add_X_pow]
  have hn : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  by_cases h : 2 ∣ m
  · rw [if_pos h, if_pos (by omega : 2 * (m / 2) = m)]
    field_simp [I_ne_zero, hn] <;> ring
  · rw [if_neg h, if_neg (by omega : 2 * (m / 2) ≠ m)]
    simp
