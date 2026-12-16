import OMAStatements.S_mo_413955
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_413955 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_413955.main := by
  intro K θ ε q M A hε hεθ hθ1 hq hM hA hK_meas hK_nonneg hK_M hK_A
  have hq_pos : 0 < q := by linarith
  have hq_nonneg : 0 ≤ q := le_of_lt hq_pos
  have hθε_pos : 0 < θ - ε := sub_pos.mpr hεθ
  let f : ℝ → ℝ := fun t => (t ^ (-(θ - ε)) * K t) ^ q / t
  have hf_meas : Measurable f :=
    (((measurable_id.pow_const (-(θ - ε))).mul hK_meas).pow_const q).div measurable_id
  have hf_nonneg : ∀ t : ℝ, 0 < t → 0 ≤ f t := by
    intro t ht
    have h1 : 0 ≤ t ^ (-(θ - ε)) := Real.rpow_nonneg (le_of_lt ht) _
    have h2 : 0 ≤ t ^ (-(θ - ε)) * K t := mul_nonneg h1 (hK_nonneg t ht)
    exact div_nonneg (Real.rpow_nonneg h2 q) (le_of_lt ht)
  have hf_le_M : ∀ t : ℝ, 0 < t → f t ≤ M ^ q * t ^ (ε * q - 1) := by
    intro t ht
    have h1 : t ^ (-(θ - ε)) * K t ≤ M * t ^ ε := by
      calc
        t ^ (-(θ - ε)) * K t ≤ t ^ (-(θ - ε)) * (M * t ^ θ) := by
          exact mul_le_mul_of_nonneg_left (hK_M t ht) (Real.rpow_nonneg (le_of_lt ht) _)
        _ = M * (t ^ (-(θ - ε)) * t ^ θ) := by ring
        _ = M * t ^ (-(θ - ε) + θ) := by rw [← Real.rpow_add ht]
        _ = M * t ^ ε := by ring_nf
    have h2 : (t ^ (-(θ - ε)) * K t) ^ q ≤ (M * t ^ ε) ^ q :=
      Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (hK_nonneg t ht)) h1
        hq_nonneg
    calc
      f t = (t ^ (-(θ - ε)) * K t) ^ q / t := rfl
      _ ≤ (M * t ^ ε) ^ q / t := div_le_div_of_nonneg_right h2 (le_of_lt ht)
      _ = M ^ q * (t ^ ε) ^ q / t := by
        rw [Real.mul_rpow hM (Real.rpow_nonneg (le_of_lt ht) _)]
      _ = M ^ q * t ^ (ε * q) / t := by rw [← Real.rpow_mul (le_of_lt ht)]
      _ = M ^ q * (t ^ (ε * q) / t ^ (1 : ℝ)) := by rw [Real.rpow_one, mul_div_assoc]
      _ = M ^ q * t ^ (ε * q - 1) := by rw [← Real.rpow_sub ht]
  have hf_le_A : ∀ t : ℝ, 0 < t → f t ≤ A ^ q * t ^ (-(θ - ε) * q - 1) := by
    intro t ht
    have h1 : t ^ (-(θ - ε)) * K t ≤ A * t ^ (-(θ - ε)) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hK_A t ht) (Real.rpow_nonneg (le_of_lt ht) _)
    have h2 : (t ^ (-(θ - ε)) * K t) ^ q ≤ (A * t ^ (-(θ - ε))) ^ q :=
      Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (hK_nonneg t ht)) h1
        hq_nonneg
    calc
      f t = (t ^ (-(θ - ε)) * K t) ^ q / t := rfl
      _ ≤ (A * t ^ (-(θ - ε))) ^ q / t := div_le_div_of_nonneg_right h2 (le_of_lt ht)
      _ = A ^ q * (t ^ (-(θ - ε))) ^ q / t := by
        rw [Real.mul_rpow hA (Real.rpow_nonneg (le_of_lt ht) _)]
      _ = A ^ q * t ^ (-(θ - ε) * q) / t := by rw [← Real.rpow_mul (le_of_lt ht)]
      _ = A ^ q * (t ^ (-(θ - ε) * q) / t ^ (1 : ℝ)) := by rw [Real.rpow_one, mul_div_assoc]
      _ = A ^ q * t ^ (-(θ - ε) * q - 1) := by rw [← Real.rpow_sub ht]
  have hεq_pos : 0 < ε * q := mul_pos hε hq_pos
  have hθεq_pos : 0 < (θ - ε) * q := mul_pos hθε_pos hq_pos
  have h_int_Ioc_rpow : IntegrableOn (fun t : ℝ => t ^ (ε * q - 1)) (Ioc 0 1) := by
    have h1 : IntervalIntegrable (fun t : ℝ => t ^ (ε * q - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h1
  have h_int_Ioc_bound : IntegrableOn (fun t : ℝ => M ^ q * t ^ (ε * q - 1)) (Ioc 0 1) :=
    h_int_Ioc_rpow.const_mul (M ^ q)
  have h_int_Ioi_rpow : IntegrableOn (fun t : ℝ => t ^ (-(θ - ε) * q - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have h_int_Ioi_bound : IntegrableOn (fun t : ℝ => A ^ q * t ^ (-(θ - ε) * q - 1)) (Ioi 1) :=
    h_int_Ioi_rpow.const_mul (A ^ q)
  have hf_int_Ioc : IntegrableOn f (Ioc 0 1) := by
    refine h_int_Ioc_bound.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (hf_nonneg t ht.1)]
    exact hf_le_M t ht.1
  have hf_int_Ioi : IntegrableOn f (Ioi 1) := by
    refine h_int_Ioi_bound.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_of_nonneg (hf_nonneg t ht0)]
    exact hf_le_A t ht0
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := Ioc_disjoint_Ioi_same
  have hf_int : IntegrableOn f (Ioi 0) := by
    rw [hunion]
    exact hf_int_Ioc.union hf_int_Ioi
  refine ⟨hf_int, ?_⟩
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi hf_int_Ioc hf_int_Ioi]
  have hIoc_le : ∫ t in Ioc (0 : ℝ) 1, f t ≤ M ^ q / (ε * q) := by
    calc
      ∫ t in Ioc (0 : ℝ) 1, f t
        ≤ ∫ t in Ioc (0 : ℝ) 1, M ^ q * t ^ (ε * q - 1) :=
          setIntegral_mono_on hf_int_Ioc h_int_Ioc_bound measurableSet_Ioc fun t ht =>
            hf_le_M t ht.1
      _ = M ^ q * ∫ t in Ioc (0 : ℝ) 1, t ^ (ε * q - 1) := integral_const_mul _ _
      _ = M ^ q * ∫ t in (0 : ℝ)..1, t ^ (ε * q - 1) := by
          rw [intervalIntegral.integral_of_le zero_le_one]
      _ = M ^ q * (((1 : ℝ) ^ (ε * q - 1 + 1) - (0 : ℝ) ^ (ε * q - 1 + 1)) / (ε * q - 1 + 1)) := by
          rw [integral_rpow (Or.inl (by linarith))]
      _ = M ^ q / (ε * q) := by
          have hexp : ε * q - 1 + 1 = ε * q := by ring
          rw [hexp, Real.one_rpow, Real.zero_rpow (ne_of_gt hεq_pos), sub_zero, mul_one_div]
  have hIoi_le : ∫ t in Ioi (1 : ℝ), f t ≤ A ^ q / ((θ - ε) * q) := by
    calc
      ∫ t in Ioi (1 : ℝ), f t
        ≤ ∫ t in Ioi (1 : ℝ), A ^ q * t ^ (-(θ - ε) * q - 1) :=
          setIntegral_mono_on hf_int_Ioi h_int_Ioi_bound measurableSet_Ioi fun t ht =>
            hf_le_A t (lt_trans zero_lt_one ht)
      _ = A ^ q * ∫ t in Ioi (1 : ℝ), t ^ (-(θ - ε) * q - 1) := integral_const_mul _ _
      _ = A ^ q * (-(1 : ℝ) ^ (-(θ - ε) * q - 1 + 1) / (-(θ - ε) * q - 1 + 1)) := by
          rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
      _ = A ^ q / ((θ - ε) * q) := by
          have hexp : -(θ - ε) * q - 1 + 1 = -((θ - ε) * q) := by ring
          rw [hexp, Real.one_rpow, neg_div_neg_eq, mul_one_div]
  linarith
