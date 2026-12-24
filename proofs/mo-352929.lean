import OMAStatements.S_mo_352929
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open OMA.S_mo_352929 MeasureTheory

private lemma pos_one_add_sq (r : ℝ) : 0 < 1 + r ^ 2 := by positivity

private lemma hasDerivAt_resonanceProfile (r : ℝ) :
    HasDerivAt resonanceProfile (-r * (1 + r ^ 2) ^ (-(3 / 2 : ℝ))) r := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * r) r := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hadd := (hasDerivAt_const r (1 : ℝ)).add hsq
    simpa [Pi.add_def] using hadd
  have h2 := h1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (ne_of_gt (pos_one_add_sq r)))
  unfold resonanceProfile
  convert h2 using 1
  have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
  rw [hexp]
  ring

private lemma deriv_resonanceProfile :
    deriv resonanceProfile = fun r : ℝ => -r * (1 + r ^ 2) ^ (-(3 / 2 : ℝ)) := by
  ext r
  exact (hasDerivAt_resonanceProfile r).deriv

private lemma hasDerivAt_deriv_resonanceProfile (r : ℝ) :
    HasDerivAt (deriv resonanceProfile)
      ((2 * r ^ 2 - 1) * (1 + r ^ 2) ^ (-(5 / 2 : ℝ))) r := by
  rw [deriv_resonanceProfile]
  have h1 : HasDerivAt (fun x : ℝ => -x) (-1) r := (hasDerivAt_id r).neg
  have hbase : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * r) r := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hadd := (hasDerivAt_const r (1 : ℝ)).add hsq
    simpa [Pi.add_def] using hadd
  have h2 := hbase.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl (ne_of_gt (pos_one_add_sq r)))
  have hmul : HasDerivAt (fun x : ℝ => -x * (1 + x ^ 2) ^ (-(3 / 2 : ℝ)))
      (-1 * (1 + r ^ 2) ^ (-(3 / 2 : ℝ)) +
        -r * (2 * r * -(3 / 2 : ℝ) * (1 + r ^ 2) ^ (-(3 / 2 : ℝ) - 1))) r :=
    h1.mul h2
  convert hmul using 1
  have hp : 0 < 1 + r ^ 2 := pos_one_add_sq r
  have hsplit : (1 + r ^ 2) ^ (-(3 / 2 : ℝ)) = (1 + r ^ 2) * (1 + r ^ 2) ^ (-(5 / 2 : ℝ)) := by
    conv_lhs => rw [show (-(3 / 2 : ℝ)) = 1 + -(5 / 2 : ℝ) by norm_num]
    rw [Real.rpow_add hp, Real.rpow_one]
  have hexp : -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) := by norm_num
  rw [hexp, hsplit]
  ring

private lemma integrand_eq (σ r : ℝ) :
    r ^ 2 * ((1 + r ^ 2) ^ (-σ / 2) * resonanceProfile r) ^ 2 =
      r ^ 2 * (1 + r ^ 2) ^ (-(1 + σ)) := by
  unfold resonanceProfile
  have hp : 0 < 1 + r ^ 2 := pos_one_add_sq r
  rw [← Real.rpow_add hp, ← Real.rpow_natCast ((1 + r ^ 2) ^ _) 2, ← Real.rpow_mul (le_of_lt hp)]
  congr 2
  push_cast
  ring

private lemma integrable_iff (σ : ℝ) :
    IntegrableOn
      (fun r : ℝ => r ^ 2 * ((1 + r ^ 2) ^ (-σ / 2) * resonanceProfile r) ^ 2)
      (Set.Ioi (0 : ℝ)) ↔ 1 / 2 < σ := by
  simp_rw [integrand_eq]
  constructor
  · intro hInt
    have hInt1 : IntegrableOn (fun r : ℝ => r ^ 2 * (1 + r ^ 2) ^ (-(1 + σ))) (Set.Ioi (1 : ℝ)) :=
      hInt.mono_set (Set.Ioi_subset_Ioi (by norm_num))
    by_contra hle
    push Not at hle
    have hnot : ¬ IntegrableOn (fun r : ℝ => r ^ (-(2 * σ))) (Set.Ioi (1 : ℝ)) := by
      rw [integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)]
      linarith
    apply hnot
    have hpos : 0 ≤ (2 : ℝ) ^ (-(1 + σ)) := Real.rpow_nonneg (by norm_num) _
    have hgt : 0 < (2 : ℝ) ^ (-(1 + σ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hmeas : AEStronglyMeasurable (fun r : ℝ => r ^ (-(2 * σ))) (volume.restrict (Set.Ioi (1 : ℝ))) :=
      (ContinuousOn.rpow_const continuousOn_id (fun r hr => Or.inl (ne_of_gt (lt_trans zero_lt_one hr)))).aestronglyMeasurable
        measurableSet_Ioi
    by_cases hσ : -1 ≤ σ
    · have hdom : IntegrableOn (fun r : ℝ => (2 : ℝ) ^ (-(1 + σ)) * r ^ (-(2 * σ))) (Set.Ioi (1 : ℝ)) := by
        refine Integrable.mono' hInt1 (hmeas.const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr1 : 1 < r := hr
        have hr0 : 0 < r := lt_trans zero_lt_one hr1
        rw [Real.norm_of_nonneg (mul_nonneg hpos (Real.rpow_nonneg (le_of_lt hr0) _))]
        have h1r2 : 1 + r ^ 2 ≤ 2 * r ^ 2 := by nlinarith
        have hpow_le : (2 * r ^ 2) ^ (-(1 + σ)) ≤ (1 + r ^ 2) ^ (-(1 + σ)) :=
          Real.rpow_le_rpow_of_nonpos (pos_one_add_sq r) h1r2 (by linarith)
        rw [Real.mul_rpow (by norm_num) (sq_nonneg r)] at hpow_le
        have hrpow : r ^ 2 * (r ^ 2) ^ (-(1 + σ)) = r ^ (-(2 * σ)) := by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_mul (le_of_lt hr0), ← Real.rpow_add hr0]
          congr 1; push_cast; ring
        calc
          (2 : ℝ) ^ (-(1 + σ)) * r ^ (-(2 * σ))
            = r ^ 2 * ((2 : ℝ) ^ (-(1 + σ)) * (r ^ 2) ^ (-(1 + σ))) := by rw [← hrpow]; ring
          _ ≤ r ^ 2 * (1 + r ^ 2) ^ (-(1 + σ)) :=
              mul_le_mul_of_nonneg_left hpow_le (sq_nonneg r)
      have hsc := hdom.const_mul ((2 : ℝ) ^ (-(1 + σ)))⁻¹
      refine hsc.congr (Filter.Eventually.of_forall (fun r => ?_))
      dsimp only
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hgt), one_mul]
    · push Not at hσ
      refine Integrable.mono' hInt1 hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := lt_trans zero_lt_one hr
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hr0) _)]
      have hpow_le : (r ^ 2) ^ (-(1 + σ)) ≤ (1 + r ^ 2) ^ (-(1 + σ)) :=
        Real.rpow_le_rpow (sq_nonneg r) (by linarith) (by linarith)
      have hrpow : r ^ 2 * (r ^ 2) ^ (-(1 + σ)) = r ^ (-(2 * σ)) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul (le_of_lt hr0), ← Real.rpow_add hr0]
        congr 1; push_cast; ring
      rw [← hrpow]
      exact mul_le_mul_of_nonneg_left hpow_le (sq_nonneg r)
  · intro hσ
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
      (Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)).symm
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · have hcont : ContinuousOn (fun r : ℝ => r ^ 2 * (1 + r ^ 2) ^ (-(1 + σ))) (Set.Icc 0 1) := by
        refine (continuousOn_pow 2).mul ?_
        exact (continuousOn_const.add (continuousOn_pow 2)).rpow_const
          (fun r _ => Or.inl (ne_of_gt (pos_one_add_sq r)))
      exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    · have hrpow_int : IntegrableOn (fun r : ℝ => r ^ (-(2 * σ))) (Set.Ioi (1 : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
      have hmeas : AEStronglyMeasurable
          (fun r : ℝ => r ^ 2 * (1 + r ^ 2) ^ (-(1 + σ))) (volume.restrict (Set.Ioi (1 : ℝ))) := by
        refine ((continuousOn_pow 2).mul ?_).aestronglyMeasurable measurableSet_Ioi
        exact (continuousOn_const.add (continuousOn_pow 2)).rpow_const
          (fun r _ => Or.inl (ne_of_gt (pos_one_add_sq r)))
      refine Integrable.mono' hrpow_int hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := lt_trans zero_lt_one hr
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg r) (Real.rpow_nonneg (le_of_lt (pos_one_add_sq r)) _))]
      have hpow_le : (1 + r ^ 2) ^ (-(1 + σ)) ≤ (r ^ 2) ^ (-(1 + σ)) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr0) (by linarith) (by linarith)
      have hrpow : r ^ 2 * (r ^ 2) ^ (-(1 + σ)) = r ^ (-(2 * σ)) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul (le_of_lt hr0), ← Real.rpow_add hr0]
        congr 1; push_cast; ring
      rw [← hrpow]
      exact mul_le_mul_of_nonneg_left hpow_le (sq_nonneg r)

theorem OMA.solution : type_of% @OMA.S_mo_352929.main := by
  refine ⟨?_, integrable_iff, ?_⟩
  · intro r hr
    have hd1 : deriv resonanceProfile r = -r * (1 + r ^ 2) ^ (-(3 / 2 : ℝ)) :=
      (hasDerivAt_resonanceProfile r).deriv
    have hd2 : deriv (deriv resonanceProfile) r =
        (2 * r ^ 2 - 1) * (1 + r ^ 2) ^ (-(5 / 2 : ℝ)) :=
      (hasDerivAt_deriv_resonanceProfile r).deriv
    rw [hd1, hd2]
    unfold resonancePotential resonanceProfile
    have hp : 0 < 1 + r ^ 2 := pos_one_add_sq r
    have hsplit : (1 + r ^ 2) ^ (-(3 / 2 : ℝ)) = (1 + r ^ 2) * (1 + r ^ 2) ^ (-(5 / 2 : ℝ)) := by
      conv_lhs => rw [show (-(3 / 2 : ℝ)) = 1 + -(5 / 2 : ℝ) by norm_num]
      rw [Real.rpow_add hp, Real.rpow_one]
    have hpot : (1 + r ^ 2) ^ (-(2 : ℝ)) * (1 + r ^ 2) ^ (-(1 / 2 : ℝ)) =
        (1 + r ^ 2) ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_add hp]
      congr 1
      norm_num
    rw [mul_assoc, hpot, hsplit]
    have hrne : r ≠ 0 := ne_of_gt hr
    field_simp [hrne]
    ring
  · have h0 := (integrable_iff 0).not.mpr (by norm_num)
    simpa using h0
