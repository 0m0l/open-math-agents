import OMAStatements.S_mo_293429

open OMA.S_mo_293429
open MeasureTheory Set

namespace OMA.S_mo_293429

lemma not_integrableOn_Iio_neg_rpow (a : ℝ) :
    ¬ IntegrableOn (fun s : ℝ => (-s) ^ a) (Iio 0) := by
  have hmap : IntegrableOn (fun x : ℝ => x ^ a) (Ioi 0) ↔
      IntegrableOn (fun s : ℝ => (-s) ^ a) (Iio 0) := by
    let e : MeasurableEmbedding (fun x : ℝ => -x) :=
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    simpa [Function.comp_def, e] using
      e.integrableOn_map_iff (μ := volume) (f := fun x : ℝ => x ^ a) (s := Ioi 0)
  exact fun h => not_integrableOn_Ioi_rpow a (hmap.mpr h)

end OMA.S_mo_293429

theorem OMA.solution : type_of% @OMA.S_mo_293429.main := by
  intro α t _hα ht h
  have h0 : IntegrableOn
      (fun s : ℝ => ((t - s) ^ α + (max (-s) 0) ^ α) ^ (2 : ℕ)) (Iio 0) :=
    h.mono_set (Iio_subset_Iio ht.le)
  have hg_int : IntegrableOn (fun s : ℝ => (-s) ^ (2 * α)) (Iio 0) := by
    refine Integrable.mono' h0 ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Iio
      have hcont_rpow : ContinuousOn (fun x : ℝ => x ^ (2 * α)) (Ioi 0) := by
        intro x hx
        exact (Real.continuousAt_rpow_const x (2 * α)
          (Or.inl (ne_of_gt hx))).continuousWithinAt
      have hneg : ContinuousOn (fun s : ℝ => -s) (Iio 0) := continuous_neg.continuousOn
      have hmap : MapsTo (fun s : ℝ => -s) (Iio 0) (Ioi 0) := by
        intro s hs
        simpa using hs
      simpa [Function.comp_def] using hcont_rpow.comp hneg hmap
    · filter_upwards [ae_restrict_mem measurableSet_Iio] with s hs
      have hs0 : s < 0 := hs
      have hts : 0 ≤ t - s := by linarith
      have hns : 0 ≤ -s := by linarith
      have hmax : max (-s) 0 = -s := max_eq_left hns
      have ha : 0 ≤ (t - s) ^ α := Real.rpow_nonneg hts α
      have hb : 0 ≤ (-s) ^ α := Real.rpow_nonneg hns α
      have hsq : ((-s) ^ α) ^ (2 : ℕ) ≤
          ((t - s) ^ α + (-s) ^ α) ^ (2 : ℕ) := by
        nlinarith [sq_nonneg ((t - s) ^ α), mul_nonneg ha hb]
      have hpow : ((-s) ^ α) ^ (2 : ℕ) = (-s) ^ (2 * α) := by
        calc
          ((-s) ^ α) ^ (2 : ℕ) = (-s) ^ (α * (2 : ℝ)) :=
            (Real.rpow_mul_natCast hns α 2).symm
          _ = (-s) ^ (2 * α) := by rw [mul_comm]
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hns _), hmax, ← hpow]
      exact hsq
  exact not_integrableOn_Iio_neg_rpow (2 * α) hg_int
