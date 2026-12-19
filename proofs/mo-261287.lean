import OMAStatements.S_mo_261287
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_261287.main := by
  intro m d hd c roots weights _ hw hroot hrec hinit
  have key : ∀ k, m k = ∑ i : Fin d, weights i * roots i ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < d
      · simpa using hinit ⟨k, hk⟩
      · obtain ⟨t, rfl⟩ : ∃ t, k = t + d := ⟨k - d, by omega⟩
        rw [hrec t]
        have : ∀ j : Fin d, m (t + (j : ℕ)) = ∑ i : Fin d, weights i * roots i ^ (t + (j : ℕ)) :=
          fun j => ih _ (by omega)
        simp_rw [this, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_add, hroot i, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_add]; ring
  refine ⟨∑ i : Fin d, (weights i).toNNReal • Measure.dirac (roots i), inferInstance, fun k => ⟨?_, ?_⟩⟩
  · refine integrable_finsetSum_measure.2 fun i _ => ?_
    exact (integrable_dirac enorm_lt_top).smul_measure_nnreal
  · rw [integral_finsetSum_measure, key]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, Real.coe_toNNReal _ (hw i)]
      simp
    · intro i _
      exact (integrable_dirac enorm_lt_top).smul_measure_nnreal

