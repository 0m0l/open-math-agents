import OMAStatements.S_mo_228062

open OMA.S_mo_228062
open MeasureTheory Filter Set
open scoped MeasureTheory Topology ENNReal NNReal RealInnerProductSpace

namespace OMA.P_mo_228062

noncomputable def line (t : ℝ) : E 2 := EuclideanSpace.single 0 t

noncomputable def curve (t : ℝ) : E 2 := line t + EuclideanSpace.single 1 (t^2)

lemma line_iso : Isometry line := by
  intro x y
  simp [line]

@[simp] lemma line_zero : line 0 = 0 := by simp [line]
@[simp] lemma curve_zero : curve 0 = 0 := by simp [curve]
@[simp] lemma line_coord (t : ℝ) : line t 0 = t := by simp [line]
@[simp] lemma line_coord' (t : ℝ) : line t 1 = 0 := by simp [line, PiLp.single_apply]
@[simp] lemma curve_coord (t : ℝ) : curve t 0 = t := by simp [curve, PiLp.single_apply]
@[simp] lemma curve_coord' (t : ℝ) : curve t 1 = t^2 := by simp [curve, PiLp.single_apply]

lemma calibration : hausdorff 1 2 = μH[1] := by
  let f : ℝ → E 1 := EuclideanSpace.single 0
  have hi : Isometry f := by intro x y; simp [f]
  have he : f '' Icc (0:ℝ) 1 = unitCube 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩ i
      fin_cases i
      simpa [f] using ht
    · intro hx
      refine ⟨x 0, hx 0, ?_⟩
      ext i
      fin_cases i
      simp [f]
  have h := hi.hausdorffMeasure_image (d := 1) (Or.inl (by norm_num)) (Icc (0:ℝ) 1)
  rw [he, hausdorffMeasure_real, Real.volume_Icc] at h
  have hh : μH[(1:ℝ)] (unitCube 1) = 1 := by simpa using h
  simp [hausdorff, hh]

lemma curve_cont : Continuous curve := by
  have hi : Isometry (fun t : ℝ => EuclideanSpace.single (1 : Fin 2) t) := by
    intro x y
    simp
  exact line_iso.continuous.add (hi.continuous.comp (continuous_id.pow 2))

lemma curve_lip (a : ℝ) (ha : 0 ≤ a) :
    LipschitzOnWith (Real.toNNReal (1+2*a)) curve (Icc 0 a) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  rw [Real.coe_toNNReal', max_eq_left (show 0 ≤ 1+2*a by linarith)]
  have hxy : |x+y| ≤ 2*a := by
    rw [abs_of_nonneg (add_nonneg hx.1 hy.1)]
    linarith [hx.2, hy.2]
  calc
    dist (curve x) (curve y) ≤ dist (line x) (line y) +
        dist (EuclideanSpace.single (1 : Fin 2) (x^2)) (EuclideanSpace.single 1 (y^2)) :=
      dist_add_add_le _ _ _ _
    _ = |x-y| + |x^2-y^2| := by rw [line_iso.dist_eq]; simp [Real.dist_eq]
    _ = |x-y| + |x-y| * |x+y| := by rw [← abs_mul]; ring_nf
    _ ≤ (1+2*a)*dist x y := by
      rw [Real.dist_eq]
      nlinarith [mul_le_mul_of_nonneg_left hxy (abs_nonneg (x-y))]

lemma curve_anti : AntilipschitzWith 1 curve := by
  apply antilipschitzWith_iff_le_mul_dist.mpr
  intro x y
  simpa using PiLp.dist_apply_le (p := 2) (curve x) (curve y) (0 : Fin 2)

lemma line_measure (a : ℝ) (ha : 0 ≤ a) :
    μH[1] (line '' Icc 0 a) = ENNReal.ofReal a := by
  rw [line_iso.hausdorffMeasure_image (Or.inl (by norm_num)), hausdorffMeasure_real, Real.volume_Icc]
  simp

lemma curve_bounds (a : ℝ) (ha : 0 ≤ a) :
    ENNReal.ofReal a ≤ μH[1] (curve '' Icc 0 a) ∧
    μH[1] (curve '' Icc 0 a) ≤ ENNReal.ofReal (1+2*a) * ENNReal.ofReal a := by
  have hl := curve_anti.le_hausdorffMeasure_image (d := 1) (by norm_num) (Icc 0 a)
  have hu := (curve_lip a ha).hausdorffMeasure_image_le (d := 1) (by norm_num)
  simp only [hausdorffMeasure_real, Real.volume_Icc, sub_zero, ENNReal.rpow_one] at hl hu
  constructor
  · simpa using hl
  · exact hu

def pairSet (a : ℝ) : Set (E 2) := line '' Icc 0 a ∪ curve '' Icc 0 a

lemma pair_meas (a : ℝ) : MeasurableSet (pairSet a) :=
  ((isCompact_Icc.image line_iso.continuous).union (isCompact_Icc.image curve_cont)).isClosed.measurableSet

lemma pair_bounds (a : ℝ) (ha : 0 ≤ a) :
    ENNReal.ofReal (2*a) ≤ μH[1] (pairSet a) ∧
    μH[1] (pairSet a) ≤ ENNReal.ofReal ((2+2*a)*a) := by
  letI := Measure.nullSingletonClass_hausdorff (E 2) (d := 1) (by norm_num)
  have hi : line '' Icc 0 a ∩ curve '' Icc 0 a ⊆ {0} := by
    rintro z ⟨⟨x, hx, rfl⟩, y, hy, he⟩
    have h1 := congrArg (fun v : E 2 => v 1) he
    have h0 := congrArg (fun v : E 2 => v 0) he
    simp at h0 h1
    have hy0 : y = 0 := by nlinarith
    simp [← h0, hy0]
  have hnull : μH[1] (line '' Icc 0 a ∩ curve '' Icc 0 a) = 0 :=
    measure_mono_null hi (measure_singleton 0)
  have hsum : μH[1] (pairSet a) = μH[1] (line '' Icc 0 a) + μH[1] (curve '' Icc 0 a) := by
    have hm : MeasurableSet (curve '' Icc 0 a) := (isCompact_Icc.image curve_cont).isClosed.measurableSet
    have h := measure_union_add_inter (μ := (μH[1] : Measure (E 2))) (line '' Icc 0 a) hm
    simpa [pairSet, hnull] using h
  rw [hsum, line_measure a ha]
  obtain ⟨hl, hu⟩ := curve_bounds a ha
  constructor
  · rw [show 2*a = a+a by ring, ENNReal.ofReal_add ha ha]
    exact add_le_add_right hl _
  · rw [show (2+2*a)*a = a+(1+2*a)*a by ring, ENNReal.ofReal_add ha (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    exact add_le_add_right hu _

noncomputable def b : OrthonormalBasis (Fin 2) ℝ (E 2) := EuclideanSpace.basisFun _ _

lemma cube_pair (r : ℝ) (hr : 0 < r) (hr' : r < 2) :
    cube 1 b 0 r ∩ pairSet 1 = pairSet (r/2) := by
  ext z
  simp only [pairSet, mem_inter_iff, mem_union, mem_image]
  constructor
  · rintro ⟨hz, (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)⟩
    · left
      refine ⟨t, ⟨ht.1, ?_⟩, rfl⟩
      have h := hz (0 : Fin 2)
      simpa [b, abs_of_nonneg ht.1] using h
    · right
      refine ⟨t, ⟨ht.1, ?_⟩, rfl⟩
      have h := hz (0 : Fin 2)
      simpa [b, abs_of_nonneg ht.1] using h
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨?_, Or.inl ⟨t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩⟩
      intro i
      fin_cases i <;> simp [b, abs_of_nonneg ht.1, ht.2, show 0 ≤ r/2 by positivity]
    · refine ⟨?_, Or.inr ⟨t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩⟩
      intro i
      fin_cases i
      · simpa [b, abs_of_nonneg ht.1] using ht.2
      · have ht1 : t ≤ 1 := by linarith [ht.2]
        have h : t^2 ≤ r/2 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht1), ht.2]
        simpa [b, abs_of_nonneg (sq_nonneg t)] using h

lemma pair_rect : rectifiable 1 2 (pairSet 1) := by
  have hh := (pair_bounds 1 (by norm_num)).2
  haveI : IsFiniteMeasure ((hausdorff 1 2).restrict (pairSet 1)) := by
    rw [isFiniteMeasure_restrict, calibration]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh
  refine ⟨(pair_meas 1).nullMeasurableSet, inferInstance, Bool, inferInstance,
    fun _ => unitCube 1, fun k x => if k then curve (x 0) else line (x 0), ?_, ?_⟩
  · intro k
    have hl : LipschitzWith 1 (fun x : E 1 => x 0) := by
      apply lipschitzWith_iff_dist_le_mul.mpr
      intro x y
      simpa using PiLp.dist_apply_le (p := 2) x y (0 : Fin 1)
    cases k
    · exact ⟨1, by simpa only [mul_one, Function.comp_def, Bool.false_eq_true, if_false] using (line_iso.lipschitz.comp hl).lipschitzOnWith (s := unitCube 1)⟩
    · refine ⟨3, ?_⟩
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro x hx y hy
      have h1 := (curve_lip 1 (by norm_num)).dist_le_mul (x 0) (hx 0) (y 0) (hy 0)
      rw [Real.coe_toNNReal', max_eq_left (by norm_num)] at h1
      have h2 := hl.dist_le_mul x y
      simp only [if_true]
      norm_num at h1 h2 ⊢
      linarith
  · have hs : pairSet 1 ⊆ ⋃ k : Bool, (fun x : E 1 => if k then curve (x 0) else line (x 0)) '' unitCube 1 := by
      rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · apply mem_iUnion.mpr
        refine ⟨false, EuclideanSpace.single 0 t, ?_, by simp⟩
        intro i
        fin_cases i
        simpa using ht
      · apply mem_iUnion.mpr
        refine ⟨true, EuclideanSpace.single 0 t, ?_, by simp⟩
        intro i
        fin_cases i
        simpa using ht
    rw [diff_eq_empty.mpr hs, measure_empty]

lemma pair_tangent : approxTangent 1 (pairSet 1) 0 (b (Fin.last 1)) := by
  intro e he
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT he] with r hr
  have hes : pairSet 1 ∩ Metric.closedBall 0 r ∩
      {y | e * ‖y - 0‖ < |⟪b (Fin.last 1), y - 0⟫|} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro y ⟨⟨(⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩), hball⟩, hcone⟩
    · simp [b, Fin.last, EuclideanSpace.inner_single_left] at hcone
      exact (not_lt_of_ge (mul_nonneg he.le (norm_nonneg _))) hcone
    · have hn : t ≤ ‖curve t‖ := by
        simpa [Real.norm_eq_abs, abs_of_nonneg ht.1] using PiLp.norm_apply_le (p := 2) (curve t) (0 : Fin 2)
      have hb : ‖curve t‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hball
      have ht' : t ≤ e := by linarith [hr.2]
      simp [b, Fin.last, EuclideanSpace.inner_single_left, abs_of_nonneg (sq_nonneg t)] at hcone
      nlinarith [mul_le_mul_of_nonneg_left hn he.le, mul_nonneg ht.1 (sub_nonneg.mpr ht')]
  rw [hes]
  simp

lemma pair_density : densityOne 1 (fun r => cube 1 b 0 r ∩ pairSet 1) := by
  unfold densityOne
  have hu : Tendsto (fun r : ℝ => ENNReal.ofReal (1+r/2)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun r : ℝ => 1+r/2) := by fun_prop
    simpa using ENNReal.tendsto_ofReal ((hc.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<2 by norm_num)] with r hr
    rw [cube_pair r hr.1 hr.2, calibration, pow_one]
    have hl := (pair_bounds (r/2) (by linarith [hr.1])).1
    rw [show 2*(r/2)=r by ring] at hl
    calc
      1 = ENNReal.ofReal r / ENNReal.ofReal r := by symm; exact ENNReal.div_self (ne_of_gt (ENNReal.ofReal_pos.mpr hr.1)) ENNReal.ofReal_ne_top
      _ ≤ _ := ENNReal.div_le_div_right hl _
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<2 by norm_num)] with r hr
    rw [cube_pair r hr.1 hr.2, calibration, pow_one]
    have hh := (pair_bounds (r/2) (by linarith [hr.1])).2
    calc
      _ ≤ ENNReal.ofReal ((2+2*(r/2))*(r/2)) / ENNReal.ofReal r := ENNReal.div_le_div_right hh _
      _ = _ := by rw [← ENNReal.ofReal_div_of_pos hr.1]; congr 1; field_simp [ne_of_gt hr.1] <;> ring

lemma project_line (t : ℝ) : project 2 0 (b (Fin.last 1)) (line t) = line t := by
  simp only [project, zero_add, sub_zero]
  apply Submodule.starProjection_eq_self_iff.mpr
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [b, Fin.last, EuclideanSpace.inner_single_left]

lemma project_curve (t : ℝ) : project 2 0 (b (Fin.last 1)) (curve t) = line t := by
  have h : (Submodule.span ℝ {b (Fin.last 1)}).orthogonal.starProjection
      (EuclideanSpace.single (1 : Fin 2) (t^2)) = 0 := by
    have he : EuclideanSpace.single (1 : Fin 2) (t^2) = t^2 • b (Fin.last 1) := by
      ext i
      fin_cases i <;> simp [b, Fin.last, PiLp.single_apply]
    rw [he, map_smul, Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero]
  have hl := project_line t
  simp only [project, zero_add, sub_zero] at hl ⊢
  rw [curve, map_add, hl, h, add_zero]

end OMA.P_mo_228062

open OMA.P_mo_228062

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_228062.main) := by
  intro h
  have hx : (0 : E 2) ∈ pairSet 1 := Or.inl ⟨0, by simp, line_zero⟩
  have hd := h 1 (pairSet 1) 0 b pair_rect hx pair_tangent pair_density
  have hp : Tendsto (fun r : ℝ => hausdorff 1 2
      (project 2 0 (b (Fin.last 1)) '' (cube 1 b 0 r ∩ pairSet 1)) / ENNReal.ofReal (r^1))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (1/2))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<2 by norm_num)] with r hr
    rw [cube_pair r hr.1 hr.2, calibration, pow_one]
    have hh : project 2 0 (b (Fin.last 1)) '' pairSet (r/2) = line '' Icc 0 (r/2) := by
      rw [pairSet, image_union, image_image, image_image]
      have h1 : (fun x => project 2 0 (b (Fin.last 1)) (line x)) = line := funext project_line
      have h2 : (fun x => project 2 0 (b (Fin.last 1)) (curve x)) = line := funext project_curve
      rw [h1, h2, union_self]
    rw [hh, line_measure _ (by linarith [hr.1]), ← ENNReal.ofReal_div_of_pos hr.1]
    congr 1
    field_simp [ne_of_gt hr.1]
  have he := tendsto_nhds_unique hd hp
  have hc := congrArg ENNReal.toReal he
  norm_num [ENNReal.toReal_ofReal] at hc
