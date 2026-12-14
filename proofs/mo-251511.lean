import OMAStatements.S_mo_251511
import Mathlib

/-!
With `c = exp (x/2)`, for `z ≠ 0` we have `log (z^2) ≤ x ↔ |z| ≤ c`, so outside the null set
`{0, -c}` the event is `Iic c \ Iic (-c)`. Its probability is `cdf c - P(Iic (-c))`, and by the
symmetry of the centred Gaussian, `P(Iic (-c)) = P(Ici c) = P(Ioi c) = 1 - cdf c`.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_251511.main := by
  intro x
  have hN : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (x / 2) := ⟨_, rfl⟩
  rw [← hc]
  have hc0 : 0 < c := by rw [hc]; exact Real.exp_pos _
  have hcx : Real.exp x = c ^ 2 := by
    rw [hc, sq, ← Real.exp_add]
    congr 1
    ring
  have hS : {z : ℝ | Real.log (z ^ 2) ≤ x} =ᵐ[gaussianReal 0 1] Set.Iic c \ Set.Iic (-c) := by
    filter_upwards [Measure.ae_ne (gaussianReal 0 1) 0, Measure.ae_ne (gaussianReal 0 1) (-c)]
      with z hz hz'
    have hz2 : 0 < z ^ 2 := lt_of_le_of_ne (sq_nonneg z) (Ne.symm (pow_ne_zero 2 hz))
    have key : Real.log (z ^ 2) ≤ x ↔ |z| ≤ c := by
      rw [Real.log_le_iff_le_exp hz2, hcx, sq_le_sq, abs_of_pos hc0]
    apply propext
    show Real.log (z ^ 2) ≤ x ↔ z ≤ c ∧ ¬ z ≤ -c
    rw [key, abs_le, not_le]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, lt_of_le_of_ne h1 (Ne.symm hz')⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2.le, h1⟩
  have hsym : (gaussianReal 0 1).real (Set.Iic (-c)) = 1 - (gaussianReal 0 1).real (Set.Iic c) := by
    have hm : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg, neg_zero]
    calc (gaussianReal 0 1).real (Set.Iic (-c))
        = ((gaussianReal 0 1).map (fun x => -x)).real (Set.Iic (-c)) := by rw [hm]
      _ = (gaussianReal 0 1).real (Set.Ici c) := by
          rw [map_measureReal_apply measurable_neg measurableSet_Iic]
          congr 1
          ext z
          simp
      _ = (gaussianReal 0 1).real (Set.Ioi c) := (measureReal_congr Ioi_ae_eq_Ici).symm
      _ = 1 - (gaussianReal 0 1).real (Set.Iic c) := by
          rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have hS' : (gaussianReal 0 1).real {z : ℝ | Real.log (z ^ 2) ≤ x} =
      (gaussianReal 0 1).real (Set.Iic c \ Set.Iic (-c)) := measureReal_congr hS
  rw [hS',
    measureReal_sdiff (Set.Iic_subset_Iic.2 (by linarith)) measurableSet_Iic, cdf_eq_real, hsym]
  ring
