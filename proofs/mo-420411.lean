import OMAStatements.S_mo_420411
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_420411.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c θ z v
    refine ⟨?_, ?_, ?_⟩
    · have h : ∀ x : ℝ, Complex.normSq (Complex.exp (Complex.I * (x:ℂ))) = 1 := by
        intro x
        rw [Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I, one_pow]
      simp only [OMA.S_mo_420411.wMoment, OMA.S_mo_420411.wAct, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_mul, h, one_mul]
    · have d : ∀ x y : ℂ, HasDerivAt (fun t : ℝ => Complex.normSq (x + (t:ℂ) * y)) (2 * (star x * y).re) 0 := by
        intro x y
        have e : (fun t : ℝ => Complex.normSq (x + (t:ℂ) * y)) =
            fun t : ℝ => (x.re + t * y.re)^2 + (x.im + t * y.im)^2 := by
          funext t; simp [Complex.normSq_apply]; ring
        rw [e]
        have h1 := (((hasDerivAt_id (0:ℝ)).mul_const y.re).const_add x.re).pow 2
        have h2 := (((hasDerivAt_id (0:ℝ)).mul_const y.im).const_add x.im).pow 2
        refine (h1.add h2).congr_deriv ?_
        simp [Complex.mul_re]; ring
      unfold OMA.S_mo_420411.wMoment
      refine ((((d (z 0) (v 0)).const_mul (a:ℝ)).add ((d (z 1) (v 1)).const_mul (b:ℝ))).add
        ((d (z 2) (v 2)).const_mul (c:ℝ))).div_const 2 |>.congr_deriv ?_
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    · unfold OMA.S_mo_420411.stdSymp3
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp [Complex.mul_re, Complex.mul_im]; ring
  · intro a b E r ha hb hE hr
    have a0 : (0:ℝ) < a := Nat.cast_pos.2 ha
    have b0 : (0:ℝ) < b := Nat.cast_pos.2 hb
    have main : r ^ 2 / 2 ≤ E ^ 2 / (2 * (a : ℝ) * (b : ℝ)) → r ≤ E / Real.sqrt ((a : ℝ) * (b : ℝ)) := by
      intro h
      have s : 0 < Real.sqrt ((a:ℝ)*b) := Real.sqrt_pos.2 (mul_pos a0 b0)
      refine (pow_le_pow_iff_left₀ hr (div_nonneg hE.le s.le) two_ne_zero).1 ?_
      rw [div_pow, Real.sq_sqrt (mul_pos a0 b0).le]
      have e : E ^ 2 / (2 * (a : ℝ) * (b : ℝ)) = E^2 / (a*b) / 2 := by field_simp
      rw [e] at h
      linarith
    refine ⟨?_, main, ?_⟩
    · have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (E * t - a * t^2/2)/b) ((E - a*t)/b) t := by
        intro t
        have := (((hasDerivAt_id t).const_mul E).sub (((hasDerivAt_pow 2 t).const_mul (a:ℝ)).div_const 2)).div_const (b:ℝ)
        refine this.congr_deriv ?_
        push_cast; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      field_simp
      ring
    · intro h1 h2 h
      have := main h
      subst h1 h2
      simpa using this
  · intro n r lam V hn hr hl hV
    refine ⟨by rw [mul_pow, mul_div_assoc], fun h => ?_⟩
    have f : (0:ℝ) < Nat.factorial n := Nat.cast_pos.2 (Nat.factorial_pos n)
    rw [div_le_iff₀ f, mul_comm] at h
    have := Real.rpow_le_rpow (pow_nonneg hr n) h (show (0:ℝ) ≤ 1/(n:ℝ) by positivity)
    rwa [one_div, Real.pow_rpow_inv_natCast hr hn.ne', ← one_div] at this
  · intro s b c
    exact pow_gcd_eq_one.symm
