import OMAStatements.S_mo_442056

open MeasureTheory Set OMA.S_mo_442056
open scoped BigOperators ENNReal RealInnerProductSpace

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442056.main) := by
  intro h
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => (i : ℝ)
  obtain ⟨p, hp, -, -, -, hf, -⟩ := h 3 le_rfl 0 x (fun _ => 1 / 2) (by simp) (fun hx => by
      have := PiLp.norm_apply_le x 2
      rw [mem_sphere_zero_iff_norm.1 hx] at this
      norm_num [x] at this) (fun i j h => Fin.ext (Nat.cast_injective h)) (fun _ => by norm_num) (by norm_num)
  have e : sphereProbability 3 univ = 1 := by
    simp only [sphereProbability, coneMeasure, Measure.smul_apply, smul_eq_mul]
    rw [Measure.map_apply (by fun_prop) .univ,
      preimage_univ, Measure.restrict_apply_univ,
      (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).comap_apply,
      Subtype.image_preimage_coe, inter_comm, ← sdiff_eq, measure_sdiff_null (measure_singleton _)]
    exact ENNReal.inv_mul_cancel (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have := hf 0
  simp [factor, x, ENNReal.zero_rpow_of_neg (by linarith : -(p * 2⁻¹) < 0), e] at this
