import OMAStatements.S_mo_111586

-- Problem: Error Function limes
-- Declaration: OMA.S_mo_111586.main, from statements/mo-111586.lean
-- Credit: @sambabob. The Gaussian tail comparison follows the supplied scout plan.

open Set Real Filter MeasureTheory
open scoped Nat Topology
open OMA.S_mo_111586

private theorem exp_taylor_remainder (s : ℝ) (hs : s ≠ 0) (n : ℕ) :
    ∃ y : ℝ, exp s - (∑ j ∈ Finset.range (n + 1), s ^ j / (j ! : ℝ)) =
      exp y * s ^ (n + 1) / ((n + 1)! : ℝ) := by
  have hne : (0 : ℝ) ≠ s := Ne.symm hs
  have hdiff : ContDiff ℝ (n + 1) exp := Real.contDiff_exp
  obtain ⟨y, _, hy⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hdiff.contDiffOn
  refine ⟨y, ?_⟩
  have hd (j : ℕ) : iteratedDeriv j exp = exp := by
    simpa only [one_mul, one_pow] using iteratedDeriv_exp_const_mul j (1 : ℝ)
  have hdWithin (j : ℕ) : iteratedDerivWithin j exp (uIcc 0 s) 0 = 1 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      (Real.contDiff_exp.contDiffAt) left_mem_uIcc, hd, exp_zero]
  rw [hd, taylor_within_apply] at hy
  simpa [hdWithin, smul_eq_mul, div_eq_mul_inv, mul_comm] using hy

-- The Lagrange remainder has the sign of the first omitted power.
private theorem gaussian_taylor_bounds (t : ℝ) :
    1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120 ≤ exp (-t ^ 2) ∧
    exp (-t ^ 2) ≤ 1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 := by
  by_cases ht : t = 0
  · norm_num [ht]
  have ht' : -t ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 ht)
  obtain ⟨a, ha⟩ := exp_taylor_remainder (-t ^ 2) ht' 5
  obtain ⟨b, hb⟩ := exp_taylor_remainder (-t ^ 2) ht' 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at ha hb
  constructor
  · have h : 0 ≤ exp a * t ^ 12 / 720 := by positivity
    linear_combination -ha + h
  · have h : 0 ≤ exp b * t ^ 10 / 120 := by positivity
    linear_combination hb + h

private theorem sqrt_pi_bounds : (177 / 100 : ℝ) < √π ∧ √π < 178 / 100 := by
  have h := Real.sq_sqrt Real.pi_pos.le
  have hn := Real.sqrt_nonneg π
  constructor
  · nlinarith [Real.pi_gt_d2, sq_nonneg (√π - 177 / 100)]
  · nlinarith [Real.pi_lt_d2, sq_nonneg (√π - 178 / 100)]

private theorem erf_one_bounds : (839 / 1000 : ℝ) < erf 1 ∧ erf 1 < 845 / 1000 := by
  have hContinuous : Continuous (fun t : ℝ => exp (-t ^ 2)) := by fun_prop
  have lower : (1 - 1 / 3 + 1 / (5 * 2) - 1 / (7 * 6) + 1 / (9 * 24) - 1 / (11 * 120) : ℝ) ≤
      ∫ t in (0 : ℝ)..1, exp (-t ^ 2) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (hContinuous.intervalIntegrable 0 1) (fun t _ => (gaussian_taylor_bounds t).1)
    convert h using 1
    simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
      [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_div,
        intervalIntegral.integral_const, integral_pow]
    norm_num
  have upper : (∫ t in (0 : ℝ)..1, exp (-t ^ 2)) ≤
      (1 - 1 / 3 + 1 / (5 * 2) - 1 / (7 * 6) + 1 / (9 * 24) : ℝ) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
      (hContinuous.intervalIntegrable 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (fun t _ => (gaussian_taylor_bounds t).2)
    convert h using 1
    simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
      [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_div,
        intervalIntegral.integral_const, integral_pow]
    norm_num
  have hp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  rw [erf, div_mul_eq_mul_div]
  constructor
  · apply (lt_div_iff₀ hp).2
    linarith [sqrt_pi_bounds.2]
  · apply (div_lt_iff₀ hp).2
    linarith [sqrt_pi_bounds.1]
private theorem gaussian_integrable : Integrable (fun t : ℝ => exp (-t ^ 2)) := by
  simpa using integrable_exp_neg_mul_sq (b := 1) (by norm_num)

private theorem erf_complement (x : ℝ) (hx : 0 ≤ x) :
    1 - erf x = (2 / √π) * ∫ t in Ioi x, exp (-t ^ 2) := by
  have hg : (∫ t in Ioi (0 : ℝ), exp (-t ^ 2)) = √π / 2 := by
    simpa using integral_gaussian_Ioi 1
  have hi := intervalIntegral.integral_Ioi_sub_Ioi gaussian_integrable.integrableOn hx
  rw [hg] at hi
  rw [erf, ← hi]
  field_simp [Real.sqrt_ne_zero'.2 Real.pi_pos]
  ring

private theorem erf_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ erf x := by
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hx (fun t _ => (exp_pos _).le))

private theorem erf_le_one (x : ℝ) (hx : 0 ≤ x) : erf x ≤ 1 := by
  apply sub_nonneg.mp
  rw [erf_complement x hx]
  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi (fun t _ => (exp_pos _).le))

private theorem gaussian_first_moment_integrable :
    Integrable (fun t : ℝ => t * exp (-t ^ 2)) := by
  simpa using integrable_mul_exp_neg_mul_sq (b := 1) (by norm_num)

private theorem gaussian_first_moment (x : ℝ) :
    ∫ t in Ioi x, t * exp (-t ^ 2) = exp (-x ^ 2) / 2 := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => -(1 / 2) * exp (-s ^ 2))
      (t * exp (-t ^ 2)) t := by
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have hh : HasDerivAt (fun s : ℝ => -(1 / 2) * exp (-s ^ 2))
        (-(1 / 2) * (exp (-t ^ 2) * -(2 * t))) t :=
      hsq.neg.exp.const_mul _
    rwa [show -(1 / 2) * (exp (-t ^ 2) * -(2 * t)) = t * exp (-t ^ 2) by ring] at hh
  have ht : Tendsto (fun t : ℝ => -(1 / 2) * exp (-t ^ 2)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide))).const_mul (-(1 / 2) : ℝ)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t)
    gaussian_first_moment_integrable.integrableOn ht]
  ring

-- On the tail from x ≥ 2, the first moment divided by two bounds the Gaussian mass.
private theorem erf_defect_bound (x : ℝ) (hx : 2 ≤ x) :
    1 - erf x ≤ (3 / 10) * exp (-x ^ 2) := by
  have hcompare := setIntegral_mono_on gaussian_integrable.integrableOn
      ((gaussian_first_moment_integrable.const_mul (1 / 2 : ℝ)).integrableOn (s := Ioi x))
      measurableSet_Ioi (fun t ht => ?_)
  · rw [integral_const_mul, gaussian_first_moment] at hcompare
    rw [erf_complement x (by linarith)]
    have hs : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
    have hs' := sqrt_pi_bounds.1
    calc
      _ ≤ (2 / √π) * ((1 / 2) * (exp (-x ^ 2) / 2)) :=
        mul_le_mul_of_nonneg_left hcompare (by positivity)
      _ = (1 / (2 * √π)) * exp (-x ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).2 (by linarith)) (by positivity)
  · change exp (-t ^ 2) ≤ (1 / 2) * (t * exp (-t ^ 2))
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by have := mem_Ioi.mp ht; linarith)

private theorem erf_nat_defect (n : ℕ) :
    1 - erf ((n : ℝ) + 2) ≤ (3 / 500) * (1 / 7) ^ n := by
  have hq : exp (-1) ≤ (3 / 8 : ℝ) := by
    rw [exp_neg]
    calc
      _ ≤ (8 / 3 : ℝ)⁻¹ := (inv_le_inv₀ (exp_pos _) (by norm_num)).2
        (by linarith [exp_one_gt_d9])
      _ = _ := by norm_num
  have he : exp (-((n : ℝ) + 2) ^ 2) ≤ exp (↑(2 * n + 4 : ℕ) * (-1)) := by
    apply exp_le_exp.mpr
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hp : (3 / 8 : ℝ) ^ (2 * n + 4) ≤ (1 / 50) * (1 / 7) ^ n := by
    rw [pow_add, pow_mul, mul_comm]
    apply mul_le_mul
    · norm_num
    · exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    · positivity
    · norm_num
  calc
    _ ≤ (3 / 10) * exp (-((n : ℝ) + 2) ^ 2) := erf_defect_bound _ (le_add_of_nonneg_left (Nat.cast_nonneg n))
    _ ≤ (3 / 10) * exp (↑(2 * n + 4 : ℕ) * (-1)) := mul_le_mul_of_nonneg_left he (by norm_num)
    _ = (3 / 10) * exp (-1) ^ (2 * n + 4) := by rw [exp_nat_mul]
    _ ≤ (3 / 10) * (1 / 50 * (1 / 7) ^ n) :=
      mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (exp_pos _).le hq _).trans hp) (by norm_num)
    _ = _ := by ring

private theorem erf_tail_product :
    ∃ p : ℝ, HasProd (fun n : ℕ => erf ((n : ℝ) + 2)) p ∧ (993 / 1000 : ℝ) ≤ p ∧ p ≤ 1 := by
  classical
  let f := fun n : ℕ => erf ((n : ℝ) + 2)
  let bound := fun n : ℕ => (3 / 500 : ℝ) * (1 / 7) ^ n
  have h0 (n : ℕ) : 0 ≤ f n := erf_nonneg _ (by positivity)
  have h1 (n : ℕ) : f n ≤ 1 := erf_le_one _ (by positivity)
  have anti : Antitone (fun s : Finset ℕ => ∏ n ∈ s, f n) := by
    intro s t hst
    exact Finset.prod_le_prod_of_subset_of_le_one hst (fun n _ => h0 n) (fun n _ _ => h1 n)
  have bdd : BddBelow (Set.range fun s : Finset ℕ => ∏ n ∈ s, f n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact Finset.prod_nonneg (fun n _ => h0 n)
  -- Since each partial product is at most one, adjoining a factor adds at most its defect.
  have hdef (s : Finset ℕ) : 1 - ∏ n ∈ s, f n ≤ ∑ n ∈ s, bound n := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert n s hns ih =>
      rw [Finset.prod_insert hns, Finset.sum_insert hns]
      have hp : (∏ k ∈ s, f k) ≤ 1 :=
        Finset.prod_le_one (fun k _ => h0 k) (fun k _ => h1 k)
      have hm := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr (h1 n))
      have hn : 1 - f n ≤ bound n := erf_nat_defect n
      calc
        _ = (∏ k ∈ s, f k) * (1 - f n) + (1 - ∏ k ∈ s, f k) := by ring
        _ ≤ bound n + ∑ k ∈ s, bound k := add_le_add
          (hm.trans (by simpa only [one_mul] using hn)) ih
  have hgeom : Summable (fun n : ℕ => (1 / 7 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : (∑' n : ℕ, bound n) = 7 / 1000 := by
    dsimp only [bound]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  refine ⟨⨅ s : Finset ℕ, ∏ n ∈ s, f n, tendsto_atTop_ciInf anti bdd, ?_, ?_⟩
  · apply le_ciInf
    intro s
    have hs := (hgeom.mul_left (3 / 500 : ℝ)).sum_le_tsum s (fun n _ => show 0 ≤ bound n by positivity)
    change (∑ n ∈ s, bound n) ≤ ∑' n : ℕ, bound n at hs
    rw [hsum] at hs
    linarith [hdef s]
  · simpa only [Finset.prod_empty] using ciInf_le bdd (∅ : Finset ℕ)

theorem OMA.solution : type_of% @OMA.S_mo_111586.main := by
  obtain ⟨p, hp, hlow, hupp⟩ := erf_tail_product
  let f := fun k : ℕ => erf ((k : ℝ) + 1)
  have hshift : HasProd (fun n : ℕ => f (n + 1)) p := by
    simpa only [f, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hp
  have hmain : HasProd f (erf 1 * p) := by
    simpa only [f, Nat.cast_zero, zero_add] using HasProd.zero_mul (f := f) hshift
  refine ⟨hmain.multipliable, ?_⟩
  rw [hmain.tprod_eq]
  constructor
  · calc
      _ < (839 / 1000 : ℝ) * (993 / 1000) := by norm_num
      _ ≤ _ := mul_le_mul erf_one_bounds.1.le hlow (by norm_num) (erf_nonneg _ (by norm_num))
  · exact (mul_le_of_le_one_right (erf_nonneg _ (by norm_num)) hupp).trans_lt
      (erf_one_bounds.2.trans (by norm_num))
