import OMAStatements.S_mo_474428
import Mathlib

open MeasureTheory

namespace OMA.P_mo_474428

noncomputable def cc (y : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval (1 - y) / (n.factorial : ℝ)

theorem cc_choose (y : ℝ) (n : ℕ) : Ring.choose ((1 - y) + n - 1) n = cc y n := by
  rw [← Ring.multichoose_eq, cc, eq_div_iff (by positivity), mul_comm,
    ← Polynomial.ascPochhammer_smeval_eq_eval, ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer]
  simp

theorem cc_binom (y t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    HasSum (fun n => cc y n * t ^ n) ((1 - t) ^ (y - 1)) := by
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 - y)).hasSum (y := t)
    (by
      have : ‖t‖₊ < 1 := by
        rw [← NNReal.coe_lt_coe]; simpa [abs_of_nonneg h0] using h1
      simpa [enorm_eq_nnnorm] using this)
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, cc_choose, smul_eq_mul, zero_add] at h
  have e : (1 - t) ^ (y - 1) = 1 / (1 - t) ^ (1 - y) := by
    rw [one_div, ← Real.rpow_neg (by linarith)]
    congr 1; ring
  rw [e]; exact h

theorem cc_succ (y : ℝ) (n : ℕ) : cc y (n + 1) = cc y n * ((n + 1 - y) / (n + 1)) := by
  rw [cc, cc, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem cc_abs_succ (y : ℝ) (n : ℕ) (h : y ≤ n + 1) :
    |cc y (n + 1)| = |cc y n| * ((n + 1 - y) / (n + 1)) := by
  have h2 : (0 : ℝ) ≤ (n + 1 - y) / (n + 1) := div_nonneg (by linarith) (by positivity)
  rw [cc_succ, abs_mul, abs_of_nonneg h2]

theorem cc_summable (y : ℝ) (hy : 0 < y) : Summable (fun n : ℕ => |cc y n| / ((n : ℝ) + 1)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge y
  rw [← summable_nat_add_iff N]
  have key : ∀ M : ℕ, ∑ i ∈ Finset.range M, |cc y (i + N)| / (((i + N : ℕ) : ℝ) + 1)
      = (|cc y N| - |cc y (M + N)|) / y := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, show M + 1 + N = (M + N) + 1 by ring,
        cc_abs_succ y (M + N) (by push_cast; linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])]
      have : (0 : ℝ) < ((M + N : ℕ) : ℝ) + 1 := by positivity
      field_simp
      ring
  refine summable_of_sum_range_le (c := |cc y N| / y) (fun n => by positivity) (fun M => ?_)
  rw [key]
  exact div_le_div_of_nonneg_right (by linarith [abs_nonneg (cc y (M + N))]) hy.le

theorem beta_series (x : ℂ) (y : ℝ) (hx : 0 < x.re) (hy : 0 < y) :
    HasSum (fun n : ℕ => (cc y n : ℂ) / (x + n))
      (Complex.Gamma x * Complex.Gamma y / Complex.Gamma (x + y)) := by
  set F : ℕ → ℝ → ℂ := fun n t => (cc y n : ℂ) * (t : ℂ) ^ (x - 1 + n) with hF
  have hn0 : ∀ n : ℕ, (0 : ℝ) ≤ n := fun n => Nat.cast_nonneg n
  have hre : ∀ n : ℕ, -1 < (x - 1 + n).re := fun n => by
    simp; linarith [hn0 n]
  have hint : ∀ n, Integrable (F n) (volume.restrict (Set.Ioo 0 1)) := fun n =>
    (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_cpow' (hre n))).const_mul _)
  have hnorm : ∀ n : ℕ, ∫ t in Set.Ioo (0:ℝ) 1, ‖F n t‖ = |cc y n| / (x.re + n) := by
    intro n
    have e1 : ∫ t in Set.Ioo (0:ℝ) 1, ‖F n t‖
        = ∫ t in Set.Ioo (0:ℝ) 1, |cc y n| * t ^ (x.re - 1 + n) := by
      refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
      simp only [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
      simp
    have hr : x.re - 1 + n + 1 = x.re + n := by ring
    have hpos : 0 < x.re + n := by linarith [hn0 n]
    rw [e1, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith [hn0 n])), hr,
      Real.one_rpow, Real.zero_rpow hpos.ne', sub_zero, mul_one_div]
  have hsum : Summable (fun n => ∫ t in Set.Ioo (0:ℝ) 1, ‖F n t‖) := by
    simp_rw [hnorm]
    refine Summable.of_nonneg_of_le (fun n => div_nonneg (abs_nonneg _) (by linarith [hn0 n]))
      (fun n => ?_) ((cc_summable y hy).mul_left (1 + 1 / x.re))
    have hpos : 0 < x.re + n := by linarith [hn0 n]
    have h1 : 1 / (x.re + n) ≤ (1 + 1 / x.re) / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ hpos (by positivity)]
      have e : (1 + 1 / x.re) * (x.re + n) = x.re + n + 1 + n / x.re := by
        field_simp
        ring
      have : 0 ≤ (n : ℝ) / x.re := div_nonneg (hn0 n) hx.le
      linarith
    calc |cc y n| / (x.re + n) = |cc y n| * (1 / (x.re + n)) := by ring
      _ ≤ |cc y n| * ((1 + 1 / x.re) / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = (1 + 1 / x.re) * (|cc y n| / ((n : ℝ) + 1)) := by ring
  have main := hasSum_integral_of_summable_integral_norm hint hsum
  have e2 : ∀ n : ℕ, ∫ t in Set.Ioo (0:ℝ) 1, F n t = (cc y n : ℂ) / (x + n) := by
    intro n
    have hne : x - 1 + n + 1 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [hn0 n]
    simp only [hF]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, integral_cpow (Or.inl (hre n))]
    simp only [Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_zero, Complex.zero_cpow hne,
      sub_zero]
    rw [show x - 1 + n + 1 = x + n by ring, mul_one_div]
  have e3 : ∫ t in Set.Ioo (0:ℝ) 1, ∑' n, F n t
      = Complex.Gamma x * Complex.Gamma y / Complex.Gamma (x + y) := by
    rw [← Complex.betaIntegral_eq_Gamma_mul_div x y hx (by simpa using hy), Complex.betaIntegral,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
    have h1 := (Complex.hasSum_ofReal.2 (cc_binom y t ht.1.le ht.2)).mul_left ((t : ℂ) ^ (x - 1))
    have h2 : (fun n => F n t) = fun n => (t : ℂ) ^ (x - 1) * ((cc y n * t ^ n : ℝ) : ℂ) := by
      funext n
      simp only [hF]
      rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 ht.1.ne'), Complex.cpow_natCast]
      push_cast
      ring
    show ∑' n, F n t = _
    rw [h2, h1.tsum_eq, Complex.ofReal_cpow (by linarith [ht.2])]
    push_cast
    rfl
  simp_rw [e2] at main
  rw [e3] at main
  exact main

end OMA.P_mo_474428

theorem OMA.solution : type_of% @OMA.S_mo_474428.main := by
  intro x y hx hy
  have h := OMA.P_mo_474428.beta_series x y hx hy
  have e : (fun n : ℕ => (((ascPochhammer ℝ n).eval (1 - y) : ℝ) : ℂ) /
        ((n.factorial : ℂ) * (x + n))) = fun n : ℕ => (OMA.P_mo_474428.cc y n : ℂ) / (x + n) := by
    funext n
    rw [OMA.P_mo_474428.cc]
    push_cast
    rw [div_div]
  rw [e]
  exact h
