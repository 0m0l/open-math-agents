import OMAStatements.S_mo_242461

-- Credit: @Aryan-Poonacha (#85408).
-- Source: https://mathoverflow.net/questions/242461

open Set Filter MeasureTheory OMA.S_mo_242461
open scoped ENNReal NNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_242461.main := by
  intro _ _ P _ ε hε _
  have hprob : ENNReal.ofReal (1-ε) < P univ := by
    rw [measure_univ, ENNReal.ofReal_lt_one]
    linarith
  obtain ⟨K, _, hK, hmass⟩ := MeasurableSet.exists_lt_isCompact_of_ne_top MeasurableSet.univ (measure_ne_top P _) hprob
  refine ⟨K, hK.isClosed.measurableSet, hmass, (hK.image (continuous_eval_const 0)).isBounded, ?_⟩
  intro N
  let : MetricSpace C(ℝ≥0,ℝ) := TopologicalSpace.metrizableSpaceMetric _
  let : UniformSpace (C(ℝ≥0,ℝ) × ℝ≥0) := PseudoMetricSpace.toUniformSpace
  have unif := (hK.prod (isCompact_Icc (a := 0) (b := (N : ℝ≥0)))).uniformContinuousOn_of_continuous
    (show Continuous (fun p : C(ℝ≥0,ℝ) × ℝ≥0 => p.1 p.2) from continuous_eval).continuousOn
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  obtain ⟨r, _, hr, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.mp hη
  obtain ⟨d, hd, hdist⟩ := Metric.uniformContinuousOn_iff.mp unif r (ENNReal.ofReal_pos.mp hr)
  filter_upwards [Ioo_mem_nhdsGT hd] with δ hδ
  refine iSup₂_le fun w hw => iSup₂_le fun t s => iSup_le fun ⟨ht, hs, hds⟩ => ?_
  have near : dist (w,t) (w,s) < d := by
    simpa [Prod.dist_eq, NNReal.dist_eq] using hds.trans_lt hδ.2
  have dval := hdist (w,t) ⟨hw,bot_le,ht⟩ (w,s) ⟨hw,bot_le,hs⟩ near
  exact (ENNReal.ofReal_le_ofReal (by simpa [Real.dist_eq] using dval.le)).trans hrη.le
