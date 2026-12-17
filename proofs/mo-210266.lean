import OMAStatements.S_mo_210266

open PowerSeries OMA.S_mo_210266
open scoped PowerSeries.WithPiTopology

theorem OMA.solution : type_of% @OMA.S_mo_210266.main := by
  intro f g hg
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  let term (j : ℕ) := coeff n
    (C (coeff (j+1) f / (j+1).factorial) * (X^j * ((derivative ℚ)^[j]) (g^(j+1))))
  have hterm (j : ℕ) : term j =
      if j < n then coeff (j+1) f * (n.choose j : ℚ) / (j+1 : ℚ) * coeff n (g^(j+1))
      else 0 := by
    unfold term
    rw [coeff_C_mul, coeff_X_pow_mul']
    split_ifs with hj hlt
    · rw [coeff_iterate_derivative, Nat.sub_add_cancel hj]
      have hfac : (n - j + 1).ascFactorial j = j.factorial * n.choose j := by
        rw [← Nat.add_descFactorial_eq_ascFactorial, Nat.sub_add_cancel hj,
          Nat.descFactorial_eq_factorial_mul_choose]
      rw [hfac, Nat.cast_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have h₁ : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
      have h₂ : (j : ℚ) + 1 ≠ 0 := by positivity
      field_simp
    · have heq : j = n := by omega
      subst j
      rw [coeff_iterate_derivative, Nat.sub_add_cancel (Nat.le_refl n)]
      have hz : coeff n (g ^ (n + 1)) = 0 :=
        coeff_of_lt_order n (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n)
          (le_order_pow_of_constantCoeff_eq_zero (n+1) hg))
      rw [hz, mul_zero, mul_zero]
    · omega
    · exact mul_zero _
  change HasSum term (coeff n (krewerasOGF f g - C (coeff 0 f)))
  have hs : HasSum term (∑ j ∈ Finset.range n, term j) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    rw [hterm, if_neg (by simpa using hj)]
  convert hs using 1
  simp only [krewerasOGF, add_sub_cancel_left, coeff_mk]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hterm, if_pos (Finset.mem_range.mp hj)]
