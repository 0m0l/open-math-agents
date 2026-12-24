import OMAReductions.R_mo_347351_R2

-- Step mo-347351.R2.H3: hypothesis H3 of reduction mo-347351.R2
-- Credit: @survexman
-- H3 := ∀ (K : Sphere → Sphere → ℝ) (k : ℕ) (v : Fin k → Sphere) (b : Fin k → ℝ),     (∀ i, 0 ≤ b i) → (∑ i, b i) = 1 →     ∃ ν : Measure Sphere, IsProbabilityMeasure ν ∧       (∫ y, (∫ z, K y z ∂ν) ∂ν) = ∑ i, b i * ∑ j, b j * K (v i) (v j)
-- Proof: take ν = ∑ i, b i • δ (v i). Every function is integrable against a finite
-- combination of Dirac masses, and its integral is the weighted sum of point values.

namespace OMA.P_mo_347351_R2_H3

open MeasureTheory OMA.S_mo_347351

private theorem integral_comb {k : ℕ} (v : Fin k → Sphere) (b : Fin k → ℝ) (hb : ∀ i, 0 ≤ b i)
    (f : Sphere → ℝ) :
    ∫ y, f y ∂(∑ i, ENNReal.ofReal (b i) • Measure.dirac (v i)) = ∑ i, b i * f (v i) := by
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hb i), smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem h3 : OMA.R_mo_347351_R2.H3 := by
  intro K k v b hb hsum
  refine ⟨∑ i, ENNReal.ofReal (b i) • Measure.dirac (v i), ⟨?_⟩, ?_⟩
  · simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hb i), hsum, ENNReal.ofReal_one]
  · rw [integral_comb v b hb]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_comb v b hb]

end OMA.P_mo_347351_R2_H3

theorem OMA.solution : OMA.R_mo_347351_R2.H3 := OMA.P_mo_347351_R2_H3.h3
