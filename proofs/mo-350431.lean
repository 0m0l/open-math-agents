import OMAStatements.S_mo_350431
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace OMA.S_mo_350431.Sol

open Complex Real intervalIntegral

private lemma norm_sq_dirichlet_poly (N : ℕ) (σ t : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(σ : ℂ) - Complex.I * (t : ℂ))‖ ^ 2 =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log ((n : ℝ) / (m : ℝ))) := by
  let a : ℕ → ℂ := fun k =>
    Complex.ofReal ((k : ℝ) ^ (-σ)) * Complex.exp (-Complex.I * ((t * Real.log (k : ℝ) : ℝ) : ℂ))
  have hsum : (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(σ : ℂ) - Complex.I * (t : ℂ))) =
      ∑ n ∈ Finset.Icc 1 N, a n := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : (0 : ℝ) < (k : ℝ) := by
      have : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      positivity
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hk0.ne')]
    have hlog : Complex.log (k : ℂ) = (Real.log (k : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log hk0.le]
    rw [hlog]
    have hexp : Complex.exp ((Real.log (k : ℝ) : ℂ) * (-(σ : ℂ) - Complex.I * (t : ℂ))) =
        Complex.exp (-((σ * Real.log (k : ℝ) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((t * Real.log (k : ℝ) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hcoef : Complex.exp (-((σ * Real.log (k : ℝ) : ℝ) : ℂ)) =
        Complex.ofReal ((k : ℝ) ^ (-σ)) := by
      rw [Real.rpow_def_of_pos hk0, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hexp, hcoef]
  rw [hsum, ← Complex.normSq_eq_norm_sq]
  have hnsq : (Complex.normSq (∑ n ∈ Finset.Icc 1 N, a n) : ℂ) =
      (∑ m ∈ Finset.Icc 1 N, a m) * starRingEnd ℂ (∑ n ∈ Finset.Icc 1 N, a n) := by
    rw [Complex.normSq_eq_conj_mul_self, mul_comm]
  have hre : Complex.normSq (∑ n ∈ Finset.Icc 1 N, a n) =
      ((∑ m ∈ Finset.Icc 1 N, a m) * starRingEnd ℂ (∑ n ∈ Finset.Icc 1 N, a n)).re := by
    exact_mod_cast congrArg Complex.re hnsq
  rw [hre, map_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hm0 : (0 : ℝ) < (m : ℝ) := by
    have : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    positivity
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    positivity
  have ha_conj : starRingEnd ℂ (a n) =
      Complex.ofReal ((n : ℝ) ^ (-σ)) * Complex.exp (Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ)) := by
    simp only [a, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I]
    congr 2
    ring
  rw [ha_conj]
  have hprod : a m * (Complex.ofReal ((n : ℝ) ^ (-σ)) *
        Complex.exp (Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ))) =
      Complex.ofReal ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) *
        Complex.exp (((t * Real.log ((n : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    calc
      _ = Complex.ofReal ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) *
          (Complex.exp (-Complex.I * ((t * Real.log (m : ℝ) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ))) := by
        dsimp only [a]
        simp only [Complex.ofReal_mul]
        ring
      _ = _ := by
        rw [← Complex.exp_add, Real.log_div hn0.ne' hm0.ne']
        congr 2
        push_cast
        ring
  rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private lemma integral_norm_sq_eq (N : ℕ) (σ T : ℝ) :
    (∫ t in (0 : ℝ)..T, ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(σ : ℂ) - Complex.I * (t : ℂ))‖ ^ 2) =
      T * (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(2 * σ))) +
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
          (m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ) *
            (Real.sin (T * Real.log ((n : ℝ) / (m : ℝ))) / Real.log ((n : ℝ) / (m : ℝ))) := by
  simp_rw [norm_sq_dirichlet_poly N σ]
  have hint1 : ∀ m ∈ Finset.Icc 1 N,
      IntervalIntegrable (fun t => ∑ n ∈ Finset.Icc 1 N,
        (m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log ((n : ℝ) / (m : ℝ))))
        MeasureTheory.volume 0 T := fun _ _ => Continuous.intervalIntegrable (by fun_prop) 0 T
  rw [intervalIntegral.integral_finsetSum hint1]
  have hint2 : ∀ m ∈ Finset.Icc 1 N,
      (∫ t in (0 : ℝ)..T, ∑ n ∈ Finset.Icc 1 N,
        (m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log ((n : ℝ) / (m : ℝ)))) =
      T * (m : ℝ) ^ (-(2 * σ)) +
        ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
          (m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ) *
            (Real.sin (T * Real.log ((n : ℝ) / (m : ℝ))) / Real.log ((n : ℝ) / (m : ℝ))) := by
    intro m hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by
      have : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      positivity
    have hint2' : ∀ n ∈ Finset.Icc 1 N,
        IntervalIntegrable (fun t =>
          (m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log ((n : ℝ) / (m : ℝ))))
          MeasureTheory.volume 0 T := fun _ _ => Continuous.intervalIntegrable (by fun_prop) 0 T
    rw [intervalIntegral.integral_finsetSum hint2', ← Finset.add_sum_erase _ _ hm]
    have hdiag : (∫ t in (0 : ℝ)..T,
        (m : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) * Real.cos (t * Real.log ((m : ℝ) / (m : ℝ)))) =
        T * (m : ℝ) ^ (-(2 * σ)) := by
      rw [div_self hm0.ne', Real.log_one]
      simp only [mul_zero, Real.cos_zero, mul_one, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul]
      rw [← Real.rpow_add hm0]
      congr 2
      ring
    rw [hdiag]
    congr 1
    have herase : (Finset.Icc 1 N).erase m = (Finset.Icc 1 N).filter (· ≠ m) := by
      ext n
      simp [Finset.mem_erase, Finset.mem_filter, and_comm]
    rw [herase]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_mem := (Finset.mem_filter.mp hn).1
    have hne : n ≠ m := (Finset.mem_filter.mp hn).2
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := (Finset.mem_Icc.mp hn_mem).1
      positivity
    have hc_ne : Real.log ((n : ℝ) / (m : ℝ)) ≠ 0 := by
      refine Real.log_ne_zero_of_pos_of_ne_one (div_pos hn0 hm0) ?_
      intro hdiv
      apply hne
      exact_mod_cast (div_eq_one_iff_eq hm0.ne').mp hdiv
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_right Real.cos hc_ne]
    simp only [zero_mul, integral_cos, Real.sin_zero, sub_zero, smul_eq_mul, div_eq_inv_mul]
  rw [Finset.sum_congr rfl hint2, Finset.sum_add_distrib, Finset.mul_sum]

private lemma integral_bound (N : ℕ) (σ T : ℝ) :
    |(∫ t in (0 : ℝ)..T, ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(σ : ℂ) - Complex.I * (t : ℂ))‖ ^ 2) -
      T * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(2 * σ))| ≤
    2 * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
      ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) / |Real.log ((n : ℝ) / (m : ℝ))| := by
  rw [integral_norm_sq_eq N σ T, add_sub_cancel_left]
  have h1 :
      |∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
        (m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ) *
          (Real.sin (T * Real.log ((n : ℝ) / (m : ℝ))) / Real.log ((n : ℝ) / (m : ℝ)))| ≤
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
        ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) / |Real.log ((n : ℝ) / (m : ℝ))| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [abs_mul, abs_mul, abs_div]
    have hm_nn : 0 ≤ (m : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg m) _
    have hn_nn : 0 ≤ (n : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    rw [abs_of_nonneg hm_nn, abs_of_nonneg hn_nn, mul_div_assoc']
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (mul_nonneg hm_nn hn_nn) (Real.abs_sin_le_one _))
      (abs_nonneg _)
  have hnonneg : 0 ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
      ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) / |Real.log ((n : ℝ) / (m : ℝ))| :=
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ =>
      div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (abs_nonneg _)
  linarith

end OMA.S_mo_350431.Sol

theorem OMA.solution : type_of% @OMA.S_mo_350431.main := by
  intro N σ
  refine ⟨fun T _ => OMA.S_mo_350431.Sol.integral_bound N σ T, ?_⟩
  set S : ℝ := ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(2 * σ))
  set C : ℝ := 2 * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
    ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) / |Real.log ((n : ℝ) / (m : ℝ))|
  have hInv : Filter.Tendsto (fun T : ℝ => T⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have hC : Filter.Tendsto (fun _ : ℝ => C) Filter.atTop (nhds C) := tendsto_const_nhds
  have hLim : Filter.Tendsto (fun T : ℝ => C * T⁻¹) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hC.mul hInv
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Filter.Eventually.of_forall fun T => norm_nonneg _) ?_ hLim
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
  have hI := OMA.S_mo_350431.Sol.integral_bound N σ T
  rw [Real.norm_eq_abs]
  calc
    |(1 / T) * (∫ t in (0 : ℝ)..T,
        ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(σ : ℂ) - Complex.I * (t : ℂ))‖ ^ 2) - S|
      = |(1 / T) * ((∫ t in (0 : ℝ)..T,
          ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(σ : ℂ) - Complex.I * (t : ℂ))‖ ^ 2) - T * S)| := by
        congr 1
        field_simp [hT.ne']
    _ = |1 / T| * |(∫ t in (0 : ℝ)..T,
          ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(σ : ℂ) - Complex.I * (t : ℂ))‖ ^ 2) - T * S| :=
        abs_mul _ _
    _ = T⁻¹ * |(∫ t in (0 : ℝ)..T,
          ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(σ : ℂ) - Complex.I * (t : ℂ))‖ ^ 2) - T * S| := by
        rw [one_div, abs_of_pos (inv_pos.mpr hT)]
    _ ≤ T⁻¹ * C := mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hT.le)
    _ = C * T⁻¹ := mul_comm _ _
