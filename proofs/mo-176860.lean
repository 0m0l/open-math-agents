import OMAStatements.S_mo_176860

open OMA.S_mo_176860
open MeasureTheory Set
open scoped ENNReal MeasureTheory


theorem OMA.solution : type_of% @OMA.S_mo_176860.main := by
  intro D _ _ _ _ ω hfin hω
  have bound (x y : D) : dist x y ≤ 2 * Real.pi - ω := by
    let f : D → ℝ := fun z => dist z x
    have hf : LipschitzWith 1 f := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      simpa [f, Real.dist_eq] using abs_dist_sub_le a b x
    have sub : Set.Icc 0 (dist x y) ⊆ f '' Set.univ := by
      simpa [f, dist_comm y x] using
        (isPreconnected_univ.intermediate_value (Set.mem_univ x) (Set.mem_univ y)
          hf.continuous.continuousOn)
    have est := (measure_mono (μ := MeasureTheory.Measure.hausdorffMeasure 1) sub).trans
      (hf.hausdorffMeasure_image_le (by norm_num) Set.univ)
    rw [MeasureTheory.hausdorffMeasure_real, Real.volume_Icc] at est
    simp only [sub_zero, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at est
    have h := ENNReal.toReal_mono hfin est
    rw [ENNReal.toReal_ofReal dist_nonneg] at h
    rw [hω, sub_sub_cancel]
    exact h
  refine ⟨bound, ?_⟩
  constructor
  · intro h
    exact ⟨fun x y => dist_le_zero.mp (by simpa [h] using bound x y)⟩
  · intro hs
    obtain ⟨x⟩ := (inferInstance : Nonempty D)
    have hu : (Set.univ : Set D) = {x} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨Set.mem_univ x, fun y _ => hs.elim y x⟩
    rw [hω, hu]
    letI := Measure.nullSingletonClass_hausdorff D (show (0 : ℝ) < 1 by norm_num)
    simp
