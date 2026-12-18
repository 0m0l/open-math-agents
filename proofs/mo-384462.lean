import OMAStatements.S_mo_384462
import Mathlib
-- Credit: @pankajarm

namespace OMA.X212w8F

open Complex ComplexConjugate

lemma prod_term (σ L t : ℝ) (m n : ℕ) :
    Complex.exp (-(m : ℂ) * ((σ : ℂ) + (t : ℂ) * I) * (L : ℂ)) *
      conj (Complex.exp (-(n : ℂ) * ((σ : ℂ) + (t : ℂ) * I) * (L : ℂ))) =
    ((Real.exp (-((m : ℝ) + n) * σ * L) : ℝ) : ℂ) *
      Complex.exp ((((n : ℂ) - m) * L * I) * (t : ℂ)) := by
  rw [← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_neg, map_add, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  push_cast
  ring

lemma int_exp (L T : ℝ) (hT : T * L = 2 * Real.pi) (m n : ℕ) :
    ∫ t in (0 : ℝ)..T, Complex.exp ((((n : ℂ) - m) * L * I) * (t : ℂ)) =
      if m = n then (T : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp
  · have hL : L ≠ 0 := by
      rintro rfl; simp at hT
    have hc : (((n : ℂ) - m) * L * I) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ (by exact_mod_cast hL)) Complex.I_ne_zero
      rw [sub_ne_zero]; exact_mod_cast (Ne.symm h)
    rw [integral_exp_mul_complex hc]
    have : (((n : ℂ) - m) * L * I) * (T : ℂ) = (((n : ℤ) - m : ℤ) : ℂ) * (2 * Real.pi * I) := by
      have hT' : (T : ℂ) * L = 2 * Real.pi := by exact_mod_cast hT
      push_cast
      linear_combination ((n : ℂ) - m) * I * hT'
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp

end OMA.X212w8F

open Complex ComplexConjugate OMA.X212w8F in
theorem OMA.solution : type_of% @OMA.S_mo_384462.main := by
  intro q hq N a σ
  have hL : 0 < Real.log q := Real.log_pos hq
  set L := Real.log q with hLdef
  have hq0 : 0 < q := by linarith
  refine ⟨?_, ?_, ?_⟩
  · set T : ℝ := 2 * Real.pi / L with hTdef
    have hTL : T * L = 2 * Real.pi := by rw [hTdef]; field_simp
    have hTpos : 0 < T := div_pos (by positivity) hL
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
    have hpt : ∀ t : ℝ, ((‖OMA.S_mo_384462.dirichletPoly q N a σ t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m : Fin N, ∑ n : Fin N, (a m * conj (a n) *
          ((Real.exp (-((m.val : ℝ) + n.val) * σ * L) : ℝ) : ℂ)) *
          Complex.exp ((((n.val : ℂ) - m.val) * L * I) * (t : ℂ)) := by
      intro t
      rw [Complex.ofReal_pow, ← Complex.mul_conj', OMA.S_mo_384462.dirichletPoly, map_sum,
        Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
      rw [map_mul, mul_mul_mul_comm, prod_term]
      ring
    simp_rw [hpt]
    have hint : ∀ (m n : Fin N), IntervalIntegrable (fun t : ℝ => (a m * conj (a n) *
          ((Real.exp (-((m.val : ℝ) + n.val) * σ * L) : ℝ) : ℂ)) *
          Complex.exp ((((n.val : ℂ) - m.val) * L * I) * (t : ℂ))) MeasureTheory.volume 0 T := by
      intro m n
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_finsetSum (fun m _ => by
      have := IntervalIntegrable.sum Finset.univ (fun n _ => hint m n)
      rw [Finset.sum_fn] at this
      exact this)]
    simp_rw [intervalIntegral.integral_finsetSum (fun n _ => hint _ n),
      intervalIntegral.integral_const_mul, int_exp L T hTL, Fin.val_inj, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hTpos.ne'
    rw [Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
    have hr : q ^ (-(2 * (n.val : ℝ)) * σ) = Real.exp (-((n.val : ℝ) + n.val) * σ * L) := by
      rw [Real.rpow_def_of_pos hq0]; congr 1; ring
    rw [hr]
    push_cast
    field_simp
  · intro hσ
    refine Finset.sum_le_sum (fun n _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    have : (0 : ℝ) ≤ n.val := by positivity
    nlinarith
  · intro hσ hN
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun n _ => ?_)
    rw [mul_left_comm, ← Real.rpow_add hq0]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    have hn : (n.val : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_sub_one_of_lt n.isLt
    nlinarith
