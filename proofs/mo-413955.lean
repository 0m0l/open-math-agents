import OMAStatements.S_mo_413955
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open OMA.S_mo_413955
open MeasureTheory Set Real intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_413955.main := by
  intro K θ ε q M A hε hεθ _ hq hM hA hK hK₀ hKM hKA
  let f : ℝ → ℝ := fun t => (t ^ (-(θ - ε)) * K t) ^ q / t
  let p := ε * q
  let r := (θ - ε) * q
  have hq₀ : 0 < q := by linarith
  have hp : 0 < p := mul_pos hε hq₀
  have hr : 0 < r := mul_pos (sub_pos.mpr hεθ) hq₀
  have hf : Measurable f := by
    dsimp [f]
    fun_prop
  have hf₀ (t : ℝ) (ht : 0 < t) : 0 ≤ f t :=
    div_nonneg (rpow_nonneg (mul_nonneg (rpow_nonneg ht.le _) (hK₀ t ht)) _) ht.le
  have bound (t C a : ℝ) (ht : 0 < t) (hC : 0 ≤ C) (h : t ^ (-(θ - ε)) * K t ≤ C * t ^ a) :
      f t ≤ C ^ q * t ^ (a * q - 1) := by
    calc
      f t ≤ (C * t ^ a) ^ q / t := by
        exact div_le_div_of_nonneg_right
          (rpow_le_rpow (mul_nonneg (rpow_nonneg ht.le _) (hK₀ t ht)) h hq₀.le) ht.le
      _ = C ^ q * t ^ (a * q - 1) := by
        rw [mul_rpow hC (rpow_nonneg ht.le _), ← rpow_mul ht.le, rpow_sub_one ht.ne',
          mul_div_assoc]
  have hsmall (t : ℝ) (ht : 0 < t) : f t ≤ M ^ q * t ^ (p - 1) := by
    apply bound t M ε ht hM
    calc
      t ^ (-(θ - ε)) * K t ≤ t ^ (-(θ - ε)) * (M * t ^ θ) :=
        mul_le_mul_of_nonneg_left (hKM t ht) (rpow_nonneg ht.le _)
      _ = M * t ^ ε := by
        rw [← mul_left_comm M, ← rpow_add ht]
        congr 2
        ring
  have hlarge (t : ℝ) (ht : 0 < t) : f t ≤ A ^ q * t ^ (-r - 1) := by
    have h := bound t A (-(θ - ε)) ht hA (by
      rw [mul_comm A]
      exact mul_le_mul_of_nonneg_left (hKA t ht) (rpow_nonneg ht.le _))
    simpa only [neg_mul, r] using h
  have hp' : -1 < p - 1 := by linarith
  have hr' : -r - 1 < -1 := by linarith
  have hleft : IntegrableOn (fun t : ℝ => M ^ q * t ^ (p - 1)) (Ioc 0 1) :=
    (intervalIntegrable_rpow' hp' (a := 0) (b := 1)).1.const_mul _
  have hright : IntegrableOn (fun t : ℝ => A ^ q * t ^ (-r - 1)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hr' zero_lt_one).const_mul _
  have hi : IntegrableOn f (Ioc 0 1) := by
    apply hleft.mono_nonneg hf.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hf₀ t ht.1
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hsmall t ht.1
  have hj : IntegrableOn f (Ioi 1) := by
    apply hright.mono_nonneg hf.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hf₀ t (zero_lt_one.trans ht)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hlarge t (zero_lt_one.trans ht)
  have ileft : (∫ t in Ioc (0 : ℝ) 1, M ^ q * t ^ (p - 1)) = M ^ q / p := by
    rw [MeasureTheory.integral_const_mul, ← integral_of_le zero_le_one, integral_rpow (Or.inl hp')]
    rw [show p - 1 + 1 = p by ring, one_rpow, zero_rpow hp.ne', sub_zero, mul_one_div]
  have iright : (∫ t in Ioi (1 : ℝ), A ^ q * t ^ (-r - 1)) = A ^ q / r := by
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt hr' zero_lt_one]
    rw [show -r - 1 + 1 = -r by ring, one_rpow, neg_div_neg_eq, mul_one_div]
  change IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi (0 : ℝ), f t) ≤ M ^ q / p + A ^ q / r
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 from zero_le_one)]
  refine ⟨hi.union hj, ?_⟩
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi hj, ← ileft, ← iright]
  exact add_le_add
    (setIntegral_mono_on hi hleft measurableSet_Ioc fun t ht => hsmall t ht.1)
    (setIntegral_mono_on hj hright measurableSet_Ioi fun t ht => hlarge t (zero_lt_one.trans ht))
