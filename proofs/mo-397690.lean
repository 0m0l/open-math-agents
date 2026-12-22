import OMAStatements.S_mo_397690

open MvPolynomial OMA.S_mo_397690

theorem OMA.solution : type_of% @OMA.S_mo_397690.main := by
  refine ⟨1, one_ne_zero, ?_, ?_⟩
  · have h0 := isWeightedHomogeneous_X ℂ coordWeights 0
    have h1 := isWeightedHomogeneous_X ℂ coordWeights 1
    have h2 := isWeightedHomogeneous_X ℂ coordWeights 2
    have h3 := isWeightedHomogeneous_X ℂ coordWeights 3
    exact ((((h2.mul (h0.pow 6)).sub (h2.mul (h1.pow 5))).add (h1.mul (h2.pow 4))).add
      (h3.pow 2)).add (((h0.pow 4).C_mul 1).mul (h1.pow 3))
  · intro p hp _
    by_contra hall
    push_neg at hall
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    have h3 := hall 3
    simp only [f, map_add, map_sub, map_mul, map_pow, map_zero, map_one, map_ofNat,
      pderiv_mul, pderiv_pow, pderiv_X, pderiv_C, eval_X, eval_C,
      Fin.isValue, Pi.single_eq_same, Pi.single_eq_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true, zero_mul, mul_zero, add_zero, zero_add, mul_one, one_mul,
      Nat.cast_ofNat, Nat.reduceSub, pow_one] at h0 h1 h2 h3
    set x := p 0; set y := p 1; set z := p 2; set w := p 3
    have hw : w = 0 := by linear_combination h3 / 2
    have hy0 : y = 0 := by
      rcases mul_eq_zero.mp (show x ^ 3 * (3 * z * x ^ 2 + 2 * y ^ 3) = 0 by
        linear_combination h0 / 2) with hx3 | hlin
      · have hx := eq_zero_of_pow_eq_zero hx3
        rw [hx] at h1 h2
        rcases mul_eq_zero.mp (show z * y ^ 5 = 0 by linear_combination (z * h2 - 4 * y * h1) / 19) with hz | hy5
        · exact eq_zero_of_pow_eq_zero (show y ^ 5 = 0 by linear_combination -h2 + 4 * y * z ^ 2 * hz)
        · exact eq_zero_of_pow_eq_zero hy5
      · rcases mul_eq_zero.mp (show y ^ 2 * (9 * x ^ 6 + 10 * y ^ 5 - 2 * y * z ^ 3) = 0 by
          linear_combination 3 * x ^ 2 * h1 + (5 * y ^ 4 - z ^ 3) * hlin) with hy2 | hrel
        · exact eq_zero_of_pow_eq_zero hy2
        · have hx6 : x ^ 6 + y ^ 5 = 0 := by linear_combination (2 * hrel + h2) / 19
          have hz3 : 2 * y * z ^ 3 - y ^ 5 = 0 := by linear_combination (9 * h2 - hrel) / 19
          exact eq_zero_of_pow_eq_zero (show y ^ 10 = 0 by
            linear_combination (27 * x ^ 6 * hz3 + 27 * y ^ 5 * hx6 -
              2 * y * (9 * z ^ 2 * x ^ 4 - 6 * z * x ^ 2 * y ^ 3 + 4 * y ^ 6) * hlin) / 11)
    rw [hy0] at h1 h2
    have hx0 := eq_zero_of_pow_eq_zero (show x ^ 6 = 0 by linear_combination h2)
    have hz0 := eq_zero_of_pow_eq_zero (show z ^ 4 = 0 by linear_combination h1)
    exact hp (funext fun i => by fin_cases i <;> assumption)
