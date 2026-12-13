import OMAStatements.S_mo_263922

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_263922.main := by
  intro d hd u hu
  have hne : (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ ≠ 0 := by
    rw [Measure.toSphere_apply_univ]
    have : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
    rw [this]
    apply mul_ne_zero
    · exact_mod_cast (by omega : d ≠ 0)
    · exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos).ne'
  have : IsProbabilityMeasure (ProbabilityTheory.cond (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ) :=
    cond_isProbabilityMeasure hne
  have h := hasSubgaussianMGF_of_mem_Icc
    (μ := ProbabilityTheory.cond (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ)
    (X := fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => inner ℝ (x : EuclideanSpace ℝ (Fin d)) u) (a := -1) (b := 1)
    (by fun_prop) ?_
  · convert h using 1
    have h2 : ‖(1 : ℝ) - -1‖₊ = 2 := by
      ext; norm_num
    rw [h2]; norm_num
  · refine Filter.Eventually.of_forall (fun x => ?_)
    have hx : ‖(x : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
    have := abs_real_inner_le_norm (x : EuclideanSpace ℝ (Fin d)) u
    rw [hx, hu, one_mul] at this
    exact abs_le.1 this
