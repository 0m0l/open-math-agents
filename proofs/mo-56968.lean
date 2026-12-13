import OMAStatements.S_mo_56968

open OMA.S_mo_56968
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal NNReal

namespace OMA.P_mo_56968

/-! ### Section 1: Properties of standardNormal, phi, centerMass, rightTail -/

noncomputable def phi (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x

lemma standardNormal_prob : IsProbabilityMeasure standardNormal :=
  instIsProbabilityMeasureGaussianReal 0 1

instance : NullSingletonClass standardNormal :=
  nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero

lemma standardNormal_noAtoms : NoAtoms standardNormal :=
  ⟨fun x => measure_singleton x⟩

lemma standardNormal_eq_withDensity :
    standardNormal = volume.withDensity (gaussianPDF 0 1) :=
  gaussianReal_of_var_ne_zero 0 one_ne_zero

lemma standardNormal_apply_eq_integral (s : Set ℝ) :
    standardNormal s = ENNReal.ofReal (∫ x in s, phi x) :=
  gaussianReal_apply_eq_integral 0 one_ne_zero s

lemma phi_nonneg (x : ℝ) : 0 ≤ phi x :=
  gaussianPDFReal_nonneg 0 1 x

lemma phi_pos (x : ℝ) : 0 < phi x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

lemma phi_integrable : Integrable phi volume :=
  integrable_gaussianPDFReal 0 1

lemma phi_continuous : Continuous phi := by
  unfold phi gaussianPDFReal
  fun_prop

lemma phi_neg (x : ℝ) : phi (-x) = phi x := by
  unfold phi gaussianPDFReal
  simp

lemma phi_lt_of_abs_lt {x y : ℝ} (h : |x| < |y|) : phi y < phi x := by
  unfold phi gaussianPDFReal
  have hc : 0 < (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ := by positivity
  apply mul_lt_mul_of_pos_left _ hc
  apply Real.exp_lt_exp.mpr
  have hsq : x ^ 2 < y ^ 2 := sq_lt_sq.mpr h
  norm_num
  linarith

lemma phi_le_of_abs_le {x y : ℝ} (h : |x| ≤ |y|) : phi y ≤ phi x := by
  rcases h.eq_or_lt with heq | hlt
  · unfold phi gaussianPDFReal
    have hsq : x ^ 2 = y ^ 2 := by rw [← sq_abs, ← sq_abs y, heq]
    simp [hsq]
  · exact (phi_lt_of_abs_lt hlt).le

lemma standardNormal_real_eq_integral (s : Set ℝ) :
    standardNormal.real s = ∫ x in s, phi x := by
  rw [Measure.real, standardNormal_apply_eq_integral, ENNReal.toReal_ofReal]
  exact setIntegral_nonneg_of_ae (ae_of_all _ phi_nonneg)

lemma standardNormal_map_neg :
    standardNormal.map (fun x : ℝ => -x) = standardNormal := by
  simpa [standardNormal] using gaussianReal_map_neg (μ := 0) (v := 1)

lemma standardNormal_Iio_neg_eq_rightTail (x : ℝ) :
    standardNormal.real (Set.Iio (-x)) = rightTail x := by
  unfold rightTail
  have hpre : (fun t : ℝ => -t) ⁻¹' Set.Ioi x = Set.Iio (-x) := by
    ext t
    simp [lt_neg]
  conv_rhs => rw [← standardNormal_map_neg]
  simp only [Measure.real]
  rw [Measure.map_apply measurable_neg measurableSet_Ioi, hpre]

lemma standardNormal_Ioo_pos {a b : ℝ} (hab : a < b) :
    0 < standardNormal.real (Set.Ioo a b) := by
  rw [standardNormal_real_eq_integral]
  exact (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ phi_nonneg)
    phi_integrable.integrableOn).mpr (by
      have hsub : Set.Ioo a b ⊆ Function.support phi ∩ Set.Ioo a b := by
        intro x hx
        exact ⟨ne_of_gt (phi_pos x), hx⟩
      calc 0 < volume (Set.Ioo a b) := by
            rw [Real.volume_Ioo]
            exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
        _ ≤ volume (Function.support phi ∩ Set.Ioo a b) := measure_mono hsub)

lemma rightTail_nonneg (x : ℝ) : 0 ≤ rightTail x :=
  ENNReal.toReal_nonneg

lemma rightTail_pos (x : ℝ) : 0 < rightTail x := by
  unfold rightTail
  have hsub : Set.Ioo x (x + 1) ⊆ Set.Ioi x := fun t ht => ht.1
  haveI : IsProbabilityMeasure standardNormal := standardNormal_prob
  calc 0 < standardNormal.real (Set.Ioo x (x + 1)) := standardNormal_Ioo_pos (by linarith)
    _ ≤ standardNormal.real (Set.Ioi x) := measureReal_mono hsub

lemma rightTail_tendsto_zero : Tendsto rightTail atTop (𝓝 0) := by
  haveI : IsProbabilityMeasure standardNormal := standardNormal_prob
  have h1 : Tendsto (fun n : ℕ => standardNormal (Set.Ioi (n : ℝ))) atTop (𝓝 0) := by
    have hempty : (⋂ n : ℕ, Set.Ioi (n : ℝ)) = ∅ := by
      ext x
      simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
      exact exists_nat_ge x
    rw [← measure_empty (μ := standardNormal), ← hempty]
    apply tendsto_measure_iInter_atTop
    · intro n; exact measurableSet_Ioi.nullMeasurableSet
    · intro m n hmn; exact Set.Ioi_subset_Ioi (Nat.cast_le.mpr hmn)
    · exact ⟨0, measure_ne_top _ _⟩
  have h2 : Tendsto (fun n : ℕ => rightTail (n : ℝ)) atTop (𝓝 0) := by
    have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
    simpa [rightTail, Measure.real, Function.comp_def] using ht
  rw [Metric.tendsto_atTop] at h2 ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h2 ε hε
  refine ⟨(N : ℝ), fun x hx => ?_⟩
  have hle : rightTail x ≤ rightTail (N : ℝ) :=
    measureReal_mono (Set.Ioi_subset_Ioi hx)
  have hnn : 0 ≤ rightTail x := rightTail_nonneg x
  have hN' := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (rightTail_nonneg (N : ℝ))] at hN'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

lemma centerMass_zero : centerMass 0 = 0 := by
  simp [centerMass]

lemma centerMass_eq_intervalIntegral (a : ℝ) (ha : 0 ≤ a) :
    centerMass a = ∫ x in (-a / 2)..(a / 2), phi x := by
  rw [centerMass, standardNormal_real_eq_integral,
    intervalIntegral.integral_of_le (by linarith),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

lemma centerMass_continuous : Continuous centerMass := by
  haveI : IsProbabilityMeasure standardNormal := standardNormal_prob
  haveI : NoAtoms standardNormal := standardNormal_noAtoms
  have h1 : Continuous (fun a : ℝ => ∫ x in (-a / 2)..(a / 2), phi x) := by
    have hlo : Continuous (fun a : ℝ => ∫ x in (0 : ℝ)..(-a / 2), phi x) :=
      (intervalIntegral.continuous_primitive (fun a b => phi_continuous.intervalIntegrable a b) 0).comp
        (by fun_prop)
    have hhi : Continuous (fun a : ℝ => ∫ x in (0 : ℝ)..(a / 2), phi x) :=
      (intervalIntegral.continuous_primitive (fun a b => phi_continuous.intervalIntegrable a b) 0).comp
        (by fun_prop)
    have heq : (fun a : ℝ => ∫ x in (-a / 2)..(a / 2), phi x) =
        fun a => (∫ x in (0 : ℝ)..(a / 2), phi x) - (∫ x in (0 : ℝ)..(-a / 2), phi x) := by
      ext a
      rw [sub_eq_add_neg, ← intervalIntegral.integral_symm 0 (-a / 2), add_comm,
        intervalIntegral.integral_add_adjacent_intervals
          (phi_continuous.intervalIntegrable _ _) (phi_continuous.intervalIntegrable _ _)]
    rw [heq]
    exact hhi.sub hlo
  have hmax : Continuous (fun a : ℝ => ∫ x in (-max a 0 / 2)..(max a 0 / 2), phi x) :=
    h1.comp (continuous_id.max continuous_const)
  have heq2 : centerMass = fun a : ℝ => ∫ x in (-max a 0 / 2)..(max a 0 / 2), phi x := by
    ext a
    by_cases ha : 0 ≤ a
    · rw [max_eq_left ha, centerMass_eq_intervalIntegral a ha]
    · push_neg at ha
      rw [max_eq_right ha.le]
      simp [centerMass, Set.Ioo_eq_empty (by linarith : ¬ -a / 2 < a / 2)]
  rw [heq2]
  exact hmax

lemma centerMass_strictMonoOn : StrictMonoOn centerMass (Set.Ici 0) := by
  haveI : IsProbabilityMeasure standardNormal := standardNormal_prob
  intro a ha b hb hab
  have hsub : Set.Ioo (-a / 2) (a / 2) ⊆ Set.Ioo (-b / 2) (b / 2) :=
    Set.Ioo_subset_Ioo (by linarith) (by linarith)
  have hdisj : Disjoint (Set.Ioo (-a / 2) (a / 2)) (Set.Ioo (a / 2) (b / 2)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [hx1.2, hx2.1]
  have hunion : Set.Ioo (-a / 2) (a / 2) ∪ Set.Ioo (a / 2) (b / 2) ⊆ Set.Ioo (-b / 2) (b / 2) := by
    intro x hx
    rcases hx with hx | hx
    · exact hsub hx
    · exact ⟨by linarith [hx.1, ha.out], hx.2⟩
  have hpos : 0 < standardNormal.real (Set.Ioo (a / 2) (b / 2)) :=
    standardNormal_Ioo_pos (by linarith)
  have hadd : standardNormal.real (Set.Ioo (-a / 2) (a / 2) ∪ Set.Ioo (a / 2) (b / 2)) =
      standardNormal.real (Set.Ioo (-a / 2) (a / 2)) + standardNormal.real (Set.Ioo (a / 2) (b / 2)) :=
    measureReal_union hdisj measurableSet_Ioo
  have hmono := measureReal_mono (μ := standardNormal) hunion
  unfold centerMass
  linarith

lemma standardNormal_compl_Icc_eq (R : ℝ) (hR : 0 ≤ R) :
    standardNormal.real (Set.Icc (-R) R)ᶜ = 2 * rightTail R := by
  haveI : IsProbabilityMeasure standardNormal := standardNormal_prob
  haveI : NoAtoms standardNormal := standardNormal_noAtoms
  have hcompl : (Set.Icc (-R) R)ᶜ = Set.Iio (-R) ∪ Set.Ioi R := by
    ext x
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]
  have hdisj : Disjoint (Set.Iio (-R)) (Set.Ioi R) :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.out, h2.out]
  rw [hcompl, measureReal_union hdisj measurableSet_Ioi,
    standardNormal_Iio_neg_eq_rightTail R]
  unfold rightTail
  ring

lemma centerMass_tendsto_one : Tendsto centerMass atTop (𝓝 1) := by
  haveI : IsProbabilityMeasure standardNormal := standardNormal_prob
  haveI : NoAtoms standardNormal := standardNormal_noAtoms
  have h1 : ∀ a : ℝ, 0 ≤ a → centerMass a = 1 - 2 * rightTail (a / 2) := by
    intro a ha
    have hcompl : (Set.Ioo (-a / 2) (a / 2))ᶜ = Set.Iic (-a / 2) ∪ Set.Ici (a / 2) := by
      ext x; simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt, mem_union, mem_Iic, mem_Ici]
    have hdisj : Disjoint (Set.Iio (-a / 2)) (Set.Ioi (a / 2)) :=
      Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.out, h2.out]
    have hsum : standardNormal.real (Set.Ioo (-a / 2) (a / 2)) +
        standardNormal.real (Set.Ioo (-a / 2) (a / 2))ᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right measurableSet_Ioo.compl,
        Set.union_compl_self, probReal_univ]
    have hc : standardNormal.real (Set.Ioo (-a / 2) (a / 2))ᶜ = 2 * rightTail (a / 2) := by
      have hmeq : standardNormal (Set.Ioo (-a / 2) (a / 2))ᶜ =
          standardNormal (Set.Icc (-(a / 2)) (a / 2))ᶜ := by
        rw [show -a / 2 = -(a / 2) by ring]
        exact measure_congr Ioo_ae_eq_Icc.compl
      calc standardNormal.real (Set.Ioo (-a / 2) (a / 2))ᶜ
          = standardNormal.real (Set.Icc (-(a / 2)) (a / 2))ᶜ := by simp [Measure.real, hmeq]
        _ = 2 * rightTail (a / 2) := standardNormal_compl_Icc_eq (a / 2) (by linarith)
    unfold centerMass
    linarith
  have ht : Tendsto (fun a : ℝ => 1 - 2 * rightTail (a / 2)) atTop (𝓝 (1 - 2 * 0)) := by
    refine tendsto_const_nhds.sub (tendsto_const_nhds.mul ?_)
    exact rightTail_tendsto_zero.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  simp only [mul_zero, sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
  exact (h1 a ha).symm

lemma standardNormal_Ioo_le_centerMass_of_width {x y : ℝ} (hxy : x < y) :
    standardNormal.real (Set.Ioo x y) ≤ centerMass (y - x) := by
  let r : ℝ := (y - x) / 2
  have hr : 0 < r := by positivity
  let f : ℝ → ℝ := fun c => ∫ t in (c - r)..(c + r), phi t
  have hderiv : ∀ c : ℝ, HasDerivAt f (phi (c + r) - phi (c - r)) c := by
    intro c
    have h1 : HasDerivAt (fun u => ∫ t in (0 : ℝ)..(u + r), phi t) (phi (c + r)) c := by
      have := (intervalIntegral.integral_hasDerivAt_right
        (phi_continuous.intervalIntegrable 0 (c + r))
        (phi_continuous.stronglyMeasurableAtFilter volume (𝓝 (c + r)))
        phi_continuous.continuousAt).comp c ((hasDerivAt_id c).add_const r)
      simpa [Function.comp_def] using this
    have h2 : HasDerivAt (fun u => ∫ t in (0 : ℝ)..(u - r), phi t) (phi (c - r)) c := by
      have := (intervalIntegral.integral_hasDerivAt_right
        (phi_continuous.intervalIntegrable 0 (c - r))
        (phi_continuous.stronglyMeasurableAtFilter volume (𝓝 (c - r)))
        phi_continuous.continuousAt).comp c ((hasDerivAt_id c).sub_const r)
      simpa [Function.comp_def] using this
    have heq : f = fun u => (∫ t in (0 : ℝ)..(u + r), phi t) - (∫ t in (0 : ℝ)..(u - r), phi t) := by
      ext u
      dsimp only [f]
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (phi_continuous.intervalIntegrable (u - r) 0)
        (phi_continuous.intervalIntegrable 0 (u + r))
      rw [intervalIntegral.integral_symm 0 (u - r)] at hadj
      linarith
    rw [heq]
    exact h1.sub h2
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun c => (hderiv c).continuousAt
  have hf_le_zero : ∀ c : ℝ, f c ≤ f 0 := by
    intro c
    rcases le_total 0 c with hc | hc
    · have hanti : AntitoneOn f (Set.Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hf_cont.continuousOn
        · exact fun u _ => (hderiv u).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Ici] at hu
          rw [(hderiv u).deriv]
          have habs : |u - r| ≤ |u + r| := by
            rw [← sq_le_sq]
            nlinarith [hu.out]
          linarith [phi_le_of_abs_le habs]
      exact hanti (Set.mem_Ici.mpr le_rfl) hc hc
    · have hmono : MonotoneOn f (Set.Iic 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Iic 0) hf_cont.continuousOn
        · exact fun u _ => (hderiv u).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Iic] at hu
          rw [(hderiv u).deriv]
          have habs : |u + r| ≤ |u - r| := by
            rw [← sq_le_sq]
            nlinarith [hu.out]
          linarith [phi_le_of_abs_le habs]
      exact hmono hc (Set.mem_Iic.mpr le_rfl) hc
  have hval : standardNormal.real (Set.Ioo x y) = f ((x + y) / 2) := by
    rw [standardNormal_real_eq_integral, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hxy.le]
    dsimp only [f, r]
    congr 1 <;> ring
  have h0 : f 0 = centerMass (y - x) := by
    rw [centerMass_eq_intervalIntegral (y - x) (by linarith)]
    dsimp only [f, r]
    congr 1 <;> ring
  rw [hval, ← h0]
  exact hf_le_zero ((x + y) / 2)

lemma standardNormal_Ioo_lt_centerMass {a x y : ℝ} (hxy : x < y) (hw : y - x < a) :
    standardNormal.real (Set.Ioo x y) < centerMass a := by
  calc standardNormal.real (Set.Ioo x y)
      ≤ centerMass (y - x) := standardNormal_Ioo_le_centerMass_of_width hxy
    _ < centerMass a := centerMass_strictMonoOn (Set.mem_Ici.mpr (by linarith))
        (Set.mem_Ici.mpr (by linarith)) hw

/-! ### Section 2: Bin partition and Prokhorov weak-convergence criteria -/

lemma gridEdge_strictMono (m : ℕ) : StrictMono (gridEdge m) := by
  intro i j hij
  unfold gridEdge
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  linarith [div_lt_div_of_pos_right hij' hm]

lemma gridEdge_zero (m : ℕ) : gridEdge m 0 = -(m : ℝ) := by
  simp [gridEdge]

lemma gridEdge_top (m : ℕ) : gridEdge m (2 * m * (m + 1)) = (m : ℝ) := by
  unfold gridEdge
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hm]
  ring

lemma gridEdge_step (m i : ℕ) :
    gridEdge m (i + 1) - gridEdge m i = 1 / ((m : ℝ) + 1) := by
  unfold gridEdge
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hm]
  ring

lemma bin_measurable (m : ℕ) (i : BinIndex m) : MeasurableSet (bin m i) := by
  unfold bin
  split_ifs
  · exact measurableSet_Iio
  · exact measurableSet_Ici
  · exact measurableSet_Ico

lemma bin_nonempty (m : ℕ) (i : BinIndex m) : (bin m i).Nonempty := by
  unfold bin
  split_ifs with h0 htop
  · exact ⟨-(m : ℝ) - 1, by simp⟩
  · exact ⟨(m : ℝ), by simp⟩
  · refine ⟨gridEdge m (i.val - 1), le_rfl, ?_⟩
    apply gridEdge_strictMono
    omega

lemma bin_pairwiseDisjoint (m : ℕ) : Pairwise (fun i j => Disjoint (bin m i) (bin m j)) := by
  intro i j hij
  wlog hlt : i.val < j.val generalizing i j
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    exact (this hij.symm (by omega)).symm
  rw [Set.disjoint_left]
  intro x hxi hxj
  unfold bin at hxi hxj
  split_ifs at hxi hxj with hi0 hit hj0 hjt
  · omega
  · have : (-(m : ℝ)) ≤ (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    linarith [hxi.out, hxj.out]
  · have hge : -(m : ℝ) ≤ gridEdge m (j.val - 1) := by
      rw [← gridEdge_zero m]
      exact (gridEdge_strictMono m).monotone (Nat.zero_le _)
    linarith [hxi.out, hxj.1]
  · omega
  · omega
  · omega
  · omega
  · have hle : gridEdge m i.val ≤ (m : ℝ) := by
      rw [← gridEdge_top m]
      exact (gridEdge_strictMono m).monotone (by omega)
    linarith [hxi.2, hxj.out]
  · have hle : gridEdge m i.val ≤ gridEdge m (j.val - 1) :=
      (gridEdge_strictMono m).monotone (by omega)
    linarith [hxi.2, hxj.1]

lemma bin_iUnion (m : ℕ) : (⋃ i : BinIndex m, bin m i) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  by_cases hlo : x < -(m : ℝ)
  · refine ⟨⟨0, by omega⟩, ?_⟩
    simp [bin, hlo]
  push_neg at hlo
  by_cases hhi : (m : ℝ) ≤ x
  · refine ⟨⟨2 * m * (m + 1) + 1, by omega⟩, ?_⟩
    simp [bin, hhi]
  push_neg at hhi
  have hm : 0 < m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    subst hm0'
    simp at hlo hhi
    linarith
  let t : ℝ := (x + m) * ((m : ℝ) + 1)
  have ht0 : 0 ≤ t := mul_nonneg (by linarith) (by positivity)
  have ht_top : t < (2 * m * (m + 1) : ℕ) := by
    dsimp only [t]
    push_cast
    nlinarith
  let k : ℕ := Nat.floor t
  have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht0
  have hk_lt : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
  have hk_bound : k < 2 * m * (m + 1) := by
    have : (k : ℝ) < (2 * m * (m + 1) : ℕ) := lt_of_le_of_lt hk_le ht_top
    exact_mod_cast this
  refine ⟨⟨k + 1, by omega⟩, ?_⟩
  have h1 : k + 1 ≠ 0 := by omega
  have h2 : k + 1 ≠ 2 * m * (m + 1) + 1 := by omega
  simp only [bin, h1, h2, ↓reduceIte, Nat.add_sub_cancel, mem_Ico]
  unfold gridEdge
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hm1]
    exact hk_le
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hm1]
    push_cast
    exact hk_lt

lemma sum_standardNormal_bin (m : ℕ) :
    ∑ i : BinIndex m, standardNormal.real (bin m i) = 1 := by
  haveI : IsProbabilityMeasure standardNormal := standardNormal_prob
  rw [← measureReal_biUnion_finset (s := Finset.univ)
    (fun i _ j _ hij => bin_pairwiseDisjoint m hij)
    (fun i _ => bin_measurable m i)
    (fun i _ => measure_ne_top _ _)]
  have huniv : (⋃ i ∈ (Finset.univ : Finset (BinIndex m)), bin m i) = Set.univ := by
    simpa using bin_iUnion m
  rw [huniv, probReal_univ]

lemma bin_closure_interior (m : ℕ) (i : BinIndex m)
    (h0 : i.val ≠ 0) (htop : i.val ≠ 2 * m * (m + 1) + 1) :
    closure (bin m i) = Set.Icc (gridEdge m (i.val - 1)) (gridEdge m i.val) := by
  have hbin : bin m i = Set.Ico (gridEdge m (i.val - 1)) (gridEdge m i.val) := by
    simp [bin, h0, htop]
  rw [hbin, closure_Ico]
  exact ne_of_lt (gridEdge_strictMono m (by omega))

lemma bin_diam_interior (m : ℕ) (i : BinIndex m)
    (h0 : i.val ≠ 0) (htop : i.val ≠ 2 * m * (m + 1) + 1)
    {x y : ℝ} (hx : x ∈ closure (bin m i)) (hy : y ∈ closure (bin m i)) :
    |x - y| ≤ 1 / ((m : ℝ) + 1) := by
  rw [bin_closure_interior m i h0 htop] at hx hy
  have hstep : gridEdge m i.val - gridEdge m (i.val - 1) = 1 / ((m : ℝ) + 1) := by
    have : i.val = (i.val - 1) + 1 := by omega
    conv_lhs => rw [this]
    exact gridEdge_step m (i.val - 1)
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, hstep]

lemma isProbabilityMeasure_of_coupling {π : Measure (ℝ × ℝ)}
    (hfst : π.map Prod.fst = standardNormal) : IsProbabilityMeasure π := by
  haveI : IsProbabilityMeasure standardNormal := standardNormal_prob
  refine ⟨?_⟩
  have h1 : (π.map Prod.fst) Set.univ = 1 := by rw [hfst, measure_univ]
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h1
  exact h1

lemma hasNormalBinMasses_of_coupling {π : Measure (ℝ × ℝ)}
    (hfst : π.map Prod.fst = standardNormal) (hsnd : π.map Prod.snd = standardNormal) (m : ℕ) :
    HasNormalBinMasses m (fun i j => π.real (bin m i ×ˢ bin m j)) := by
  haveI : IsProbabilityMeasure π := isProbabilityMeasure_of_coupling hfst
  refine ⟨fun i j => ENNReal.toReal_nonneg, fun i => ?_, fun j => ?_⟩
  · rw [← measureReal_biUnion_finset (s := Finset.univ)
      (fun j₁ _ j₂ _ hne => Set.disjoint_left.mpr fun z hz1 hz2 =>
        Set.disjoint_left.mp (bin_pairwiseDisjoint m hne) hz1.2 hz2.2)
      (fun j _ => (bin_measurable m i).prod (bin_measurable m j))
      (fun j _ => measure_ne_top _ _)]
    have heq : (⋃ j ∈ (Finset.univ : Finset (BinIndex m)), bin m i ×ˢ bin m j) =
        Prod.fst ⁻¹' bin m i := by
      ext ⟨x, y⟩
      simp only [mem_iUnion, Finset.mem_univ, exists_prop, true_and, mem_prod, mem_preimage]
      constructor
      · rintro ⟨_, hx, _⟩; exact hx
      · intro hx
        have hy : y ∈ ⋃ j : BinIndex m, bin m j := by rw [bin_iUnion]; trivial
        rcases mem_iUnion.mp hy with ⟨j, hj⟩
        exact ⟨j, hx, hj⟩
    rw [heq, Measure.real, ← Measure.map_apply measurable_fst (bin_measurable m i), hfst]
    rfl
  · rw [← measureReal_biUnion_finset (s := Finset.univ)
      (fun i₁ _ i₂ _ hne => Set.disjoint_left.mpr fun z hz1 hz2 =>
        Set.disjoint_left.mp (bin_pairwiseDisjoint m hne) hz1.1 hz2.1)
      (fun i _ => (bin_measurable m i).prod (bin_measurable m j))
      (fun i _ => measure_ne_top _ _)]
    have heq : (⋃ i ∈ (Finset.univ : Finset (BinIndex m)), bin m i ×ˢ bin m j) =
        Prod.snd ⁻¹' bin m j := by
      ext ⟨x, y⟩
      simp only [mem_iUnion, Finset.mem_univ, exists_prop, true_and, mem_prod, mem_preimage]
      constructor
      · rintro ⟨_, _, hy⟩; exact hy
      · intro hy
        have hx : x ∈ ⋃ i : BinIndex m, bin m i := by rw [bin_iUnion]; trivial
        rcases mem_iUnion.mp hx with ⟨i, hi⟩
        exact ⟨i, hi, hy⟩
    rw [heq, Measure.real, ← Measure.map_apply measurable_snd (bin_measurable m j), hsnd]
    rfl

lemma possibleMass_le_one (E : Set (ℝ × ℝ)) (m : ℕ)
    {w : BinIndex m → BinIndex m → ℝ} (hw : HasNormalBinMasses m w) :
    possibleMass E m w ≤ 1 := by
  classical
  unfold possibleMass
  calc ∑ i, ∑ j, (if CellMeets E m i j then w i j else 0)
      ≤ ∑ i, ∑ j, w i j := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        split_ifs
        · exact le_rfl
        · exact hw.1 i j
    _ = ∑ i, standardNormal.real (bin m i) := by
        apply Finset.sum_congr rfl; intro i _; exact hw.2.1 i
    _ = 1 := sum_standardNormal_bin m

lemma le_possibleMass_of_coupling {π : Measure (ℝ × ℝ)}
    (hfst : π.map Prod.fst = standardNormal) (F : Set (ℝ × ℝ)) (m : ℕ) :
    π.real F ≤ possibleMass F m (fun i j => π.real (bin m i ×ˢ bin m j)) := by
  classical
  haveI : IsProbabilityMeasure π := isProbabilityMeasure_of_coupling hfst
  unfold possibleMass
  have hcov : F ⊆ ⋃ i : BinIndex m, ⋃ j : BinIndex m,
      if CellMeets F m i j then bin m i ×ˢ bin m j else ∅ := by
    intro ⟨x, y⟩ hxy
    have hx : x ∈ ⋃ i : BinIndex m, bin m i := by rw [bin_iUnion]; trivial
    have hy : y ∈ ⋃ j : BinIndex m, bin m j := by rw [bin_iUnion]; trivial
    rcases mem_iUnion.mp hx with ⟨i, hi⟩
    rcases mem_iUnion.mp hy with ⟨j, hj⟩
    refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, ?_⟩⟩
    have hcm : CellMeets F m i j := ⟨(x, y), ⟨subset_closure hi, subset_closure hj⟩, hxy⟩
    simp [hcm, hi, hj]
  calc π.real F
      ≤ π.real (⋃ i ∈ (Finset.univ : Finset (BinIndex m)),
          ⋃ j ∈ (Finset.univ : Finset (BinIndex m)),
          if CellMeets F m i j then bin m i ×ˢ bin m j else ∅) := by
        apply measureReal_mono _ (measure_ne_top _ _)
        simpa using hcov
    _ ≤ ∑ i : BinIndex m, π.real (⋃ j ∈ (Finset.univ : Finset (BinIndex m)),
          if CellMeets F m i j then bin m i ×ˢ bin m j else ∅) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ i : BinIndex m, ∑ j : BinIndex m,
          π.real (if CellMeets F m i j then bin m i ×ˢ bin m j else ∅) := by
        apply Finset.sum_le_sum; intro i _
        exact measureReal_biUnion_finset_le _ _
    _ = ∑ i : BinIndex m, ∑ j : BinIndex m,
          if CellMeets F m i j then π.real (bin m i ×ˢ bin m j) else 0 := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        split_ifs <;> simp

noncomputable def approxMeasure (m : ℕ) (w : BinIndex m → BinIndex m → ℝ)
    (p : BinIndex m → BinIndex m → ℝ × ℝ) : Measure (ℝ × ℝ) :=
  ∑ i : BinIndex m, ∑ j : BinIndex m, ENNReal.ofReal (w i j) • Measure.dirac (p i j)

lemma approxMeasure_isProb (m : ℕ) {w : BinIndex m → BinIndex m → ℝ}
    (hw : HasNormalBinMasses m w) (p : BinIndex m → BinIndex m → ℝ × ℝ) :
    IsProbabilityMeasure (approxMeasure m w p) := by
  refine ⟨?_⟩
  simp only [approxMeasure, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  have hinner : ∀ i : BinIndex m,
      ∑ j : BinIndex m, ENNReal.ofReal (w i j) = ENNReal.ofReal (∑ j : BinIndex m, w i j) :=
    fun i => (ENNReal.ofReal_sum_of_nonneg (fun j _ => hw.1 i j)).symm
  simp_rw [hinner]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hw.1 i j)]
  have hsum : ∑ i : BinIndex m, ∑ j : BinIndex m, w i j = 1 := by
    calc ∑ i, ∑ j, w i j = ∑ i, standardNormal.real (bin m i) := by
          apply Finset.sum_congr rfl; intro i _; exact hw.2.1 i
      _ = 1 := sum_standardNormal_bin m
  rw [hsum, ENNReal.ofReal_one]

lemma integral_approxMeasure_fst (m : ℕ) {w : BinIndex m → BinIndex m → ℝ}
    (hw : HasNormalBinMasses m w) (p : BinIndex m → BinIndex m → ℝ × ℝ)
    (f : BoundedContinuousFunction ℝ ℝ) :
    ∫ x, f x ∂((approxMeasure m w p).map Prod.fst) =
      ∑ i : BinIndex m, ∑ j : BinIndex m, w i j * f (p i j).1 := by
  haveI : IsProbabilityMeasure (approxMeasure m w p) := approxMeasure_isProb m hw p
  rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
  unfold approxMeasure
  have hint_inner : ∀ i : BinIndex m,
      Integrable (fun z : ℝ × ℝ => f z.1)
        (∑ j : BinIndex m, ENNReal.ofReal (w i j) • Measure.dirac (p i j)) := by
    intro i
    haveI : IsFiniteMeasure (∑ j : BinIndex m, ENNReal.ofReal (w i j) • Measure.dirac (p i j)) :=
      ⟨by
        simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
        exact ENNReal.sum_lt_top.mpr fun j _ => ENNReal.ofReal_lt_top⟩
    exact Integrable.of_bound (f.continuous.comp continuous_fst).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun z => f.norm_coe_le_norm z.1)
  rw [integral_finset_sum_measure (fun i _ => hint_inner i)]
  apply Finset.sum_congr rfl; intro i _
  rw [integral_finset_sum_measure (fun j _ => by
    haveI : IsFiniteMeasure (ENNReal.ofReal (w i j) • Measure.dirac (p i j)) := ⟨by simp⟩
    exact Integrable.of_bound (f.continuous.comp continuous_fst).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun z => f.norm_coe_le_norm z.1))]
  apply Finset.sum_congr rfl; intro j _
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw.1 i j), smul_eq_mul]

lemma integral_approxMeasure_snd (m : ℕ) {w : BinIndex m → BinIndex m → ℝ}
    (hw : HasNormalBinMasses m w) (p : BinIndex m → BinIndex m → ℝ × ℝ)
    (f : BoundedContinuousFunction ℝ ℝ) :
    ∫ y, f y ∂((approxMeasure m w p).map Prod.snd) =
      ∑ j : BinIndex m, ∑ i : BinIndex m, w i j * f (p i j).2 := by
  haveI : IsProbabilityMeasure (approxMeasure m w p) := approxMeasure_isProb m hw p
  rw [integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
  unfold approxMeasure
  have hint_inner : ∀ i : BinIndex m,
      Integrable (fun z : ℝ × ℝ => f z.2)
        (∑ j : BinIndex m, ENNReal.ofReal (w i j) • Measure.dirac (p i j)) := by
    intro i
    haveI : IsFiniteMeasure (∑ j : BinIndex m, ENNReal.ofReal (w i j) • Measure.dirac (p i j)) :=
      ⟨by
        simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
        exact ENNReal.sum_lt_top.mpr fun j _ => ENNReal.ofReal_lt_top⟩
    exact Integrable.of_bound (f.continuous.comp continuous_snd).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun z => f.norm_coe_le_norm z.2)
  rw [integral_finset_sum_measure (fun i _ => hint_inner i)]
  have h1 : ∀ i : BinIndex m,
      ∫ z, f z.2 ∂(∑ j : BinIndex m, ENNReal.ofReal (w i j) • Measure.dirac (p i j)) =
        ∑ j : BinIndex m, w i j * f (p i j).2 := by
    intro i
    rw [integral_finset_sum_measure (fun j _ => by
      haveI : IsFiniteMeasure (ENNReal.ofReal (w i j) • Measure.dirac (p i j)) := ⟨by simp⟩
      exact Integrable.of_bound (f.continuous.comp continuous_snd).aestronglyMeasurable ‖f‖
        (ae_of_all _ fun z => f.norm_coe_le_norm z.2))]
    apply Finset.sum_congr rfl; intro j _
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw.1 i j), smul_eq_mul]
  simp_rw [h1]
  exact Finset.sum_comm

lemma tendsto_integral_bins
    (w : ∀ m, BinIndex m → BinIndex m → ℝ) (hw : ∀ m, HasNormalBinMasses m (w m))
    (x : ∀ m, BinIndex m → BinIndex m → ℝ) (hx : ∀ m i j, x m i j ∈ closure (bin m i))
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun m => ∑ i : BinIndex m, ∑ j : BinIndex m, w m i j * f (x m i j))
      atTop (𝓝 (∫ t, f t ∂standardNormal)) := by
  haveI : IsProbabilityMeasure standardNormal := standardNormal_prob
  have hf_int : Integrable f standardNormal :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun t => f.norm_coe_le_norm t)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hR_ex : ∃ R : ℕ, 1 ≤ R ∧ 2 * rightTail (R : ℝ) < ε / (4 * (‖f‖ + 1)) := by
    have hpos : 0 < ε / (8 * (‖f‖ + 1)) := by positivity
    obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp rightTail_tendsto_zero) _ hpos
    obtain ⟨R, hR⟩ := exists_nat_ge (max R₀ 1)
    refine ⟨R, by exact_mod_cast le_trans (le_max_right R₀ 1) hR, ?_⟩
    have h1 := hR₀ (R : ℝ) (le_trans (le_max_left R₀ 1) hR)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (rightTail_nonneg (R : ℝ))] at h1
    have h2 : 2 * (ε / (8 * (‖f‖ + 1))) = ε / (4 * (‖f‖ + 1)) := by
      have hne : (‖f‖ + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hne]
      ring
    linarith
  obtain ⟨R, hR1, hR_tail⟩ := hR_ex
  let K : Set ℝ := Set.Icc (-(R : ℝ) - 1) ((R : ℝ) + 1)
  have huc : UniformContinuousOn f K :=
    isCompact_Icc.uniformContinuousOn_of_continuous f.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 4) (by linarith)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨max (R + 1) M₀, fun m hm => ?_⟩
  have hmR : R + 1 ≤ m := le_trans (le_max_left _ _) hm
  have hmδ : 1 / ((m : ℝ) + 1) < δ := by
    have h1 : (M₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hm)
    have h2 : 1 / δ < (m : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    rw [div_lt_iff₀ hδ_pos] at h2
    linarith
  have hint_eq : ∫ t, f t ∂standardNormal =
      ∑ i : BinIndex m, ∫ t in bin m i, f t ∂standardNormal := by
    have huniv : (⋃ i ∈ (Finset.univ : Finset (BinIndex m)), bin m i) = Set.univ := by
      simpa using bin_iUnion m
    rw [← MeasureTheory.setIntegral_univ, ← huniv,
      MeasureTheory.integral_biUnion_finset Finset.univ
        (fun i _ => bin_measurable m i)
        (fun i _ j _ hij => bin_pairwiseDisjoint m hij)
        (fun i _ => hf_int.integrableOn)]
  rw [Real.dist_eq, hint_eq, ← Finset.sum_sub_distrib]
  classical
  let Iin : Finset (BinIndex m) :=
    Finset.univ.filter (fun i : BinIndex m => (bin m i ∩ Set.Icc (-(R : ℝ)) (R : ℝ)).Nonempty)
  let Iout : Finset (BinIndex m) :=
    Finset.univ.filter (fun i : BinIndex m => ¬ (bin m i ∩ Set.Icc (-(R : ℝ)) (R : ℝ)).Nonempty)
  have hsplit : ∑ i : BinIndex m, (∑ j : BinIndex m, w m i j * f (x m i j) -
      ∫ t in bin m i, f t ∂standardNormal) =
      (∑ i ∈ Iin, (∑ j : BinIndex m, w m i j * f (x m i j) -
        ∫ t in bin m i, f t ∂standardNormal)) +
      (∑ i ∈ Iout, (∑ j : BinIndex m, w m i j * f (x m i j) -
        ∫ t in bin m i, f t ∂standardNormal)) := by
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  rw [hsplit]
  have hIn_bound : |∑ i ∈ Iin, (∑ j : BinIndex m, w m i j * f (x m i j) -
      ∫ t in bin m i, f t ∂standardNormal)| ≤ ε / 2 := by
    calc |∑ i ∈ Iin, (∑ j : BinIndex m, w m i j * f (x m i j) -
          ∫ t in bin m i, f t ∂standardNormal)|
        ≤ ∑ i ∈ Iin, |∑ j : BinIndex m, w m i j * f (x m i j) -
            ∫ t in bin m i, f t ∂standardNormal| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Iin, (ε / 2) * standardNormal.real (bin m i) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_filter] at hi
          obtain ⟨y₀, hy₀_bin, hy₀_Icc⟩ := hi.2
          have hi0 : i.val ≠ 0 := by
            intro h0
            have : y₀ < -(m : ℝ) := by simpa [bin, h0] using hy₀_bin
            have : (R : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hmR
            linarith [hy₀_Icc.1]
          have hitop : i.val ≠ 2 * m * (m + 1) + 1 := by
            intro htop
            have : (m : ℝ) ≤ y₀ := by
              have h0' : i.val ≠ 0 := hi0
              simpa [bin, h0', htop] using hy₀_bin
            have : (R : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hmR
            linarith [hy₀_Icc.2]
          have hsubK : closure (bin m i) ⊆ K := by
            intro z hz
            have hd := bin_diam_interior m i hi0 hitop hz (subset_closure hy₀_bin)
            have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
              linarith
            rw [abs_le] at hd
            exact ⟨by linarith [hy₀_Icc.1, hd.1], by linarith [hy₀_Icc.2, hd.2]⟩
          have hconst : ∑ j : BinIndex m, w m i j * f y₀ =
              ∫ _ in bin m i, f y₀ ∂standardNormal := by
            rw [← Finset.sum_mul, (hw m).2.1 i, setIntegral_const, smul_eq_mul]
          have hdiff : ∑ j : BinIndex m, w m i j * f (x m i j) -
              ∫ t in bin m i, f t ∂standardNormal =
              (∑ j : BinIndex m, w m i j * (f (x m i j) - f y₀)) -
              ∫ t in bin m i, (f t - f y₀) ∂standardNormal := by
            rw [integral_sub hf_int.integrableOn (integrableOn_const (hs := measure_ne_top _ _)),
              ← hconst]
            simp only [mul_sub, Finset.sum_sub_distrib]
            ring
          rw [hdiff]
          have hterm1 : |∑ j : BinIndex m, w m i j * (f (x m i j) - f y₀)| ≤
              (ε / 4) * standardNormal.real (bin m i) := by
            calc |∑ j : BinIndex m, w m i j * (f (x m i j) - f y₀)|
                ≤ ∑ j : BinIndex m, |w m i j * (f (x m i j) - f y₀)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j : BinIndex m, w m i j * (ε / 4) := by
                  apply Finset.sum_le_sum; intro j _
                  rw [abs_mul, abs_of_nonneg ((hw m).1 i j)]
                  apply mul_le_mul_of_nonneg_left _ ((hw m).1 i j)
                  have hd := bin_diam_interior m i hi0 hitop (hx m i j) (subset_closure hy₀_bin)
                  exact (hδ (x m i j) (hsubK (hx m i j)) y₀ (hsubK (subset_closure hy₀_bin))
                    (by rw [Real.dist_eq]; exact lt_of_le_of_lt hd hmδ)).le
              _ = (ε / 4) * standardNormal.real (bin m i) := by
                  rw [← Finset.sum_mul, (hw m).2.1 i, mul_comm]
          have hterm2 : |∫ t in bin m i, (f t - f y₀) ∂standardNormal| ≤
              (ε / 4) * standardNormal.real (bin m i) := by
            have hbound : ∀ t ∈ bin m i, ‖f t - f y₀‖ ≤ ε / 4 := by
              intro t ht
              have hd := bin_diam_interior m i hi0 hitop (subset_closure ht) (subset_closure hy₀_bin)
              rw [Real.norm_eq_abs]
              exact (hδ t (hsubK (subset_closure ht)) y₀ (hsubK (subset_closure hy₀_bin))
                (by rw [Real.dist_eq]; exact lt_of_le_of_lt hd hmδ)).le
            have := norm_setIntegral_le_of_norm_le_const (μ := standardNormal) (s := bin m i)
              (C := ε / 4) (measure_lt_top _ _) hbound
            rw [Real.norm_eq_abs] at this
            linarith
          linarith [abs_sub (∑ j : BinIndex m, w m i j * (f (x m i j) - f y₀))
            (∫ t in bin m i, (f t - f y₀) ∂standardNormal)]
      _ = (ε / 2) * ∑ i ∈ Iin, standardNormal.real (bin m i) := by rw [Finset.mul_sum]
      _ ≤ (ε / 2) * ∑ i : BinIndex m, standardNormal.real (bin m i) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact Finset.sum_le_univ_sum_of_nonneg fun i => ENNReal.toReal_nonneg
      _ = ε / 2 := by rw [sum_standardNormal_bin m, mul_one]
  have hOut_bound : |∑ i ∈ Iout, (∑ j : BinIndex m, w m i j * f (x m i j) -
      ∫ t in bin m i, f t ∂standardNormal)| < ε / 2 := by
    have hsum_out : ∑ i ∈ Iout, standardNormal.real (bin m i) ≤ 2 * rightTail (R : ℝ) := by
      rw [← measureReal_biUnion_finset (s := Iout)
        (fun i _ j _ hij => bin_pairwiseDisjoint m hij)
        (fun i _ => bin_measurable m i)
        (fun i _ => measure_ne_top _ _),
        ← standardNormal_compl_Icc_eq (R : ℝ) (Nat.cast_nonneg R)]
      apply measureReal_mono _ (measure_ne_top _ _)
      intro t ht
      simp only [mem_iUnion] at ht
      rcases ht with ⟨i, hi_out, hti⟩
      intro htIcc
      exact (Finset.mem_filter.mp hi_out).2 ⟨t, hti, htIcc⟩
    calc |∑ i ∈ Iout, (∑ j : BinIndex m, w m i j * f (x m i j) -
          ∫ t in bin m i, f t ∂standardNormal)|
        ≤ ∑ i ∈ Iout, |∑ j : BinIndex m, w m i j * f (x m i j) -
            ∫ t in bin m i, f t ∂standardNormal| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Iout, (2 * ‖f‖) * standardNormal.real (bin m i) := by
          apply Finset.sum_le_sum; intro i _
          have ht1 : |∑ j : BinIndex m, w m i j * f (x m i j)| ≤
              ‖f‖ * standardNormal.real (bin m i) := by
            calc |∑ j : BinIndex m, w m i j * f (x m i j)|
                ≤ ∑ j : BinIndex m, |w m i j * f (x m i j)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j : BinIndex m, w m i j * ‖f‖ := by
                  apply Finset.sum_le_sum; intro j _
                  rw [abs_mul, abs_of_nonneg ((hw m).1 i j)]
                  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) ((hw m).1 i j)
              _ = ‖f‖ * standardNormal.real (bin m i) := by
                  rw [← Finset.sum_mul, (hw m).2.1 i, mul_comm]
          have ht2 : |∫ t in bin m i, f t ∂standardNormal| ≤
              ‖f‖ * standardNormal.real (bin m i) := by
            have := norm_setIntegral_le_of_norm_le_const (μ := standardNormal) (s := bin m i)
              (C := ‖f‖) (measure_lt_top _ _) (fun t _ => f.norm_coe_le_norm t)
            rw [Real.norm_eq_abs] at this
            linarith
          linarith [abs_sub (∑ j : BinIndex m, w m i j * f (x m i j))
            (∫ t in bin m i, f t ∂standardNormal)]
      _ = (2 * ‖f‖) * ∑ i ∈ Iout, standardNormal.real (bin m i) := by rw [Finset.mul_sum]
      _ ≤ (2 * ‖f‖) * (2 * rightTail (R : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hsum_out (by positivity)
      _ < (2 * (‖f‖ + 1)) * (ε / (4 * (‖f‖ + 1))) := by
          have h1 : 2 * ‖f‖ < 2 * (‖f‖ + 1) := by linarith
          have h2 : 0 ≤ 2 * rightTail (R : ℝ) := mul_nonneg (by norm_num) (rightTail_nonneg _)
          calc (2 * ‖f‖) * (2 * rightTail (R : ℝ))
              ≤ (2 * (‖f‖ + 1)) * (2 * rightTail (R : ℝ)) := mul_le_mul_of_nonneg_right h1.le h2
            _ < (2 * (‖f‖ + 1)) * (ε / (4 * (‖f‖ + 1))) :=
                mul_lt_mul_of_pos_left hR_tail (by positivity)
      _ = ε / 2 := by
          have hne : (‖f‖ + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hne]
          ring
  linarith [abs_add_le
    (∑ i ∈ Iin, (∑ j : BinIndex m, w m i j * f (x m i j) - ∫ t in bin m i, f t ∂standardNormal))
    (∑ i ∈ Iout, (∑ j : BinIndex m, w m i j * f (x m i j) - ∫ t in bin m i, f t ∂standardNormal))]

noncomputable def approxProbMeasure (m : ℕ) {w : BinIndex m → BinIndex m → ℝ}
    (hw : HasNormalBinMasses m w) (p : BinIndex m → BinIndex m → ℝ × ℝ) :
    ProbabilityMeasure (ℝ × ℝ) :=
  ⟨approxMeasure m w p, approxMeasure_isProb m hw p⟩

lemma exists_coupling_cluster
    (w : ∀ m, BinIndex m → BinIndex m → ℝ) (hw : ∀ m, HasNormalBinMasses m (w m))
    (p : ∀ m, BinIndex m → BinIndex m → ℝ × ℝ)
    (hp : ∀ m i j, p m i j ∈ closure (bin m i) ×ˢ closure (bin m j)) :
    ∃ (π : ProbabilityMeasure (ℝ × ℝ)) (L : Filter ℕ),
      L.NeBot ∧ L ≤ atTop ∧
      Tendsto (fun m => approxProbMeasure m (hw m) (p m)) L (𝓝 π) ∧
      (π : Measure (ℝ × ℝ)).map Prod.fst = standardNormal ∧
      (π : Measure (ℝ × ℝ)).map Prod.snd = standardNormal := by
  let πs : ℕ → ProbabilityMeasure (ℝ × ℝ) :=
    fun m => approxProbMeasure m (hw m) (p m)
  let ν₀ : ProbabilityMeasure ℝ := ⟨standardNormal, standardNormal_prob⟩
  have hfst_lim : Tendsto (fun m => (πs m).map measurable_fst.aemeasurable) atTop (𝓝 ν₀) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hfun : (fun m => ∫ x, f x ∂(((πs m).map measurable_fst.aemeasurable : ProbabilityMeasure ℝ) :
        Measure ℝ)) = fun m => ∑ i, ∑ j, w m i j * f (p m i j).1 := by
      ext m
      rw [ProbabilityMeasure.toMeasure_map]
      exact integral_approxMeasure_fst m (hw m) (p m) f
    rw [hfun]
    exact tendsto_integral_bins w hw (fun m i j => (p m i j).1) (fun m i j => (hp m i j).1) f
  have hsnd_lim : Tendsto (fun m => (πs m).map measurable_snd.aemeasurable) atTop (𝓝 ν₀) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hfun : (fun m => ∫ y, f y ∂(((πs m).map measurable_snd.aemeasurable : ProbabilityMeasure ℝ) :
        Measure ℝ)) = fun m => ∑ j, ∑ i, w m i j * f (p m i j).2 := by
      ext m
      rw [ProbabilityMeasure.toMeasure_map]
      exact integral_approxMeasure_snd m (hw m) (p m) f
    rw [hfun]
    exact tendsto_integral_bins (fun m j i => w m i j)
      (fun m => ⟨fun j i => (hw m).1 i j, (hw m).2.2, (hw m).2.1⟩)
      (fun m j i => (p m i j).2) (fun m j i => (hp m i j).2) f
  have htight_fst : IsTightMeasureSet (Measure.fst '' {((μ : ProbabilityMeasure (ℝ × ℝ)) :
      Measure (ℝ × ℝ)) | μ ∈ Set.range πs}) := by
    have hcomp : IsCompact (closure (Set.range (fun m => (πs m).map measurable_fst.aemeasurable))) := by
      apply IsCompact.closure_of_subset hfst_lim.isCompact_insert_range
      exact Set.subset_insert _ _
    have ht := isTightMeasureSet_of_isCompact_closure hcomp
    refine ht.subset ?_
    rintro _ ⟨_, ⟨_, ⟨m, rfl⟩, rfl⟩, rfl⟩
    refine ⟨(πs m).map measurable_fst.aemeasurable, ⟨m, rfl⟩, ?_⟩
    exact ProbabilityMeasure.toMeasure_map (πs m) measurable_fst.aemeasurable
  have htight_snd : IsTightMeasureSet (Measure.snd '' {((μ : ProbabilityMeasure (ℝ × ℝ)) :
      Measure (ℝ × ℝ)) | μ ∈ Set.range πs}) := by
    have hcomp : IsCompact (closure (Set.range (fun m => (πs m).map measurable_snd.aemeasurable))) := by
      apply IsCompact.closure_of_subset hsnd_lim.isCompact_insert_range
      exact Set.subset_insert _ _
    have ht := isTightMeasureSet_of_isCompact_closure hcomp
    refine ht.subset ?_
    rintro _ ⟨_, ⟨_, ⟨m, rfl⟩, rfl⟩, rfl⟩
    refine ⟨(πs m).map measurable_snd.aemeasurable, ⟨m, rfl⟩, ?_⟩
    exact ProbabilityMeasure.toMeasure_map (πs m) measurable_snd.aemeasurable
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) |
      μ ∈ Set.range πs} := IsTightMeasureSet.prodMk htight_fst htight_snd
  have hcomp : IsCompact (closure (Set.range πs)) :=
    isCompact_closure_of_isTightMeasureSet htight
  have hmem : ∀ᶠ m in atTop, πs m ∈ closure (Set.range πs) :=
    Eventually.of_forall fun m => subset_closure ⟨m, rfl⟩
  obtain ⟨π, -, hcl⟩ := hcomp.exists_clusterPt (f := Filter.map πs atTop)
    (Filter.le_principal_iff.mpr hmem)
  let L : Filter ℕ := atTop ⊓ Filter.comap πs (𝓝 π)
  have hL_ne : L.NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    rw [Filter.inf_eq_bot_iff] at hbot
    obtain ⟨U, hU, V, hV, hUV⟩ := hbot
    obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.mp hV
    have hdisj : Disjoint (πs '' U) W := Set.disjoint_left.mpr fun y ⟨n, hnU, hny⟩ hyW => by
      have hnV : n ∈ V := hWV (show πs n ∈ W by rwa [hny])
      have : n ∈ U ∩ V := ⟨hnU, hnV⟩
      rw [hUV] at this
      exact this
    have h1 : W ∈ 𝓝 π ⊓ Filter.map πs atTop := Filter.mem_inf_of_left hW
    have h2 : πs '' U ∈ 𝓝 π ⊓ Filter.map πs atTop := Filter.mem_inf_of_right (Filter.image_mem_map hU)
    have h3 : W ∩ πs '' U = ∅ := hdisj.symm.inter_eq
    have h4 : (∅ : Set (ProbabilityMeasure (ℝ × ℝ))) ∈ 𝓝 π ⊓ Filter.map πs atTop := by
      rw [← h3]; exact Filter.inter_mem h1 h2
    exact hcl.ne (Filter.empty_mem_iff_bot.mp h4)
  have hL_le : L ≤ atTop := inf_le_left
  have hL_tend : Tendsto πs L (𝓝 π) :=
    (Filter.tendsto_iff_comap.mpr inf_le_right)
  have hfst_eq : (π : Measure (ℝ × ℝ)).map Prod.fst = standardNormal := by
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous πs π hL_tend continuous_fst
    have h2 := hfst_lim.mono_left hL_le
    have heq : π.map measurable_fst.aemeasurable = ν₀ := tendsto_nhds_unique h1 h2
    have := congrArg (fun μ : ProbabilityMeasure ℝ => (μ : Measure ℝ)) heq
    simpa [ProbabilityMeasure.toMeasure_map, ν₀] using this
  have hsnd_eq : (π : Measure (ℝ × ℝ)).map Prod.snd = standardNormal := by
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous πs π hL_tend continuous_snd
    have h2 := hsnd_lim.mono_left hL_le
    have heq : π.map measurable_snd.aemeasurable = ν₀ := tendsto_nhds_unique h1 h2
    have := congrArg (fun μ : ProbabilityMeasure ℝ => (μ : Measure ℝ)) heq
    simpa [ProbabilityMeasure.toMeasure_map, ν₀] using this
  exact ⟨π, L, hL_ne, hL_le, hL_tend, hfst_eq, hsnd_eq⟩

lemma conjunct1 :
    ∀ E : Set (ℝ × ℝ), IsClosed E →
      (SupportsCoupling E ↔ ∀ m : ℕ, ∃ w : BinIndex m → BinIndex m → ℝ,
        HasNormalBinMasses m w ∧ possibleMass E m w = 1) := by
  intro E hE
  constructor
  · rintro ⟨π, hfst, hsnd, hπE⟩ m
    haveI : IsProbabilityMeasure π := isProbabilityMeasure_of_coupling hfst
    refine ⟨fun i j => π.real (bin m i ×ˢ bin m j),
      hasNormalBinMasses_of_coupling hfst hsnd m, ?_⟩
    apply le_antisymm
    · exact possibleMass_le_one E m (hasNormalBinMasses_of_coupling hfst hsnd m)
    · have h1 : π.real E = 1 := by simp [Measure.real, hπE]
      rw [← h1]
      exact le_possibleMass_of_coupling hfst E m
  · intro hall
    classical
    choose w hw hpm using hall
    have hp_ex : ∀ m (i j : BinIndex m), ∃ z : ℝ × ℝ,
        z ∈ closure (bin m i) ×ˢ closure (bin m j) ∧ (CellMeets E m i j → z ∈ E) := by
      intro m i j
      by_cases hcm : CellMeets E m i j
      · obtain ⟨z, hz1, hz2⟩ := hcm
        exact ⟨z, hz1, fun _ => hz2⟩
      · obtain ⟨x, hx⟩ := bin_nonempty m i
        obtain ⟨y, hy⟩ := bin_nonempty m j
        exact ⟨(x, y), ⟨subset_closure hx, subset_closure hy⟩, fun h => absurd h hcm⟩
    choose p hp_cell hp_E using hp_ex
    obtain ⟨π, L, hL_ne, hL_le, hL_tend, hfst, hsnd⟩ := exists_coupling_cluster w hw p hp_cell
    haveI : L.NeBot := hL_ne
    have hmass_one : ∀ m, approxMeasure m (w m) (p m) E = 1 := by
      intro m
      have hzero : ∀ i j, ¬ CellMeets E m i j → w m i j = 0 := by
        intro i j hncm
        by_contra hne
        have hpos : 0 < w m i j := lt_of_le_of_ne ((hw m).1 i j) (Ne.symm hne)
        have hlt : possibleMass E m (w m) < ∑ i', ∑ j', w m i' j' := by
          unfold possibleMass
          apply Finset.sum_lt_sum
          · intro i' _
            apply Finset.sum_le_sum; intro j' _
            split_ifs
            · exact le_rfl
            · exact (hw m).1 i' j'
          · refine ⟨i, Finset.mem_univ i, ?_⟩
            apply Finset.sum_lt_sum
            · intro j' _
              split_ifs
              · exact le_rfl
              · exact (hw m).1 i j'
            · refine ⟨j, Finset.mem_univ j, ?_⟩
              simp [hncm, hpos]
        have hsum1 : ∑ i', ∑ j', w m i' j' = 1 := by
          calc ∑ i', ∑ j', w m i' j' = ∑ i', standardNormal.real (bin m i') := by
                apply Finset.sum_congr rfl; intro i' _; exact (hw m).2.1 i'
            _ = 1 := sum_standardNormal_bin m
        linarith [hpm m]
      have hle : approxMeasure m (w m) (p m) E ≤ 1 := by
        haveI := approxMeasure_isProb m (hw m) (p m)
        exact prob_le_one
      apply le_antisymm hle
      simp only [approxMeasure, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
        smul_eq_mul, Measure.dirac_apply' _ hE.measurableSet]
      have hterm : ∀ i j, ENNReal.ofReal (w m i j) * E.indicator 1 (p m i j) =
          ENNReal.ofReal (w m i j) := by
        intro i j
        by_cases hcm : CellMeets E m i j
        · simp [Set.indicator_of_mem (hp_E m i j hcm)]
        · simp [hzero i j hcm]
      simp_rw [hterm]
      have hinner : ∀ i : BinIndex m,
          ∑ j : BinIndex m, ENNReal.ofReal (w m i j) = ENNReal.ofReal (∑ j : BinIndex m, w m i j) :=
        fun i => (ENNReal.ofReal_sum_of_nonneg (fun j _ => (hw m).1 i j)).symm
      simp_rw [hinner]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => (hw m).1 i j)]
      have hsum1 : ∑ i', ∑ j', w m i' j' = 1 := by
        calc ∑ i', ∑ j', w m i' j' = ∑ i', standardNormal.real (bin m i') := by
              apply Finset.sum_congr rfl; intro i' _; exact (hw m).2.1 i'
          _ = 1 := sum_standardNormal_bin m
      rw [hsum1, ENNReal.ofReal_one]
    have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hL_tend hE
    have hlim' : L.limsup (fun m => approxMeasure m (w m) (p m) E) ≤ (π : Measure (ℝ × ℝ)) E := hlim
    simp only [hmass_one, limsup_const] at hlim'
    refine ⟨(π : Measure (ℝ × ℝ)), hfst, hsnd, le_antisymm prob_le_one hlim'⟩

lemma conjunct2 :
    ∀ E : Set (ℝ × ℝ), MeasurableSet E →
      (SupportsCoupling E ↔ ∃ K : ℕ → Set (ℝ × ℝ),
        Monotone K ∧ (∀ k, IsCompact (K k) ∧ K k ⊆ E) ∧
        ∀ m : ℕ, ∃ w : BinIndex m → BinIndex m → ℝ, HasNormalBinMasses m w ∧
          ∀ k ≤ m, 1 - (1 / 2 : ℝ) ^ (k + 1) ≤ possibleMass (K k) m w) := by
  intro E hE
  constructor
  · rintro ⟨π, hfst, hsnd, hπE⟩
    haveI : IsProbabilityMeasure π := isProbabilityMeasure_of_coupling hfst
    have hC_ex : ∀ k : ℕ, ∃ C : Set (ℝ × ℝ),
        C ⊆ E ∧ IsCompact C ∧ π E < π C + ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
      intro k
      have hpos : ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ≠ 0 := by
        exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
      exact hE.exists_isCompact_lt_add (measure_ne_top π E) hpos
    choose C hCE hC_comp hC_mass using hC_ex
    let K : ℕ → Set (ℝ × ℝ) := fun k => ⋃ j ∈ Finset.range (k + 1), C j
    refine ⟨K, ?_, ?_, ?_⟩
    · intro a b hab
      apply Set.biUnion_subset_biUnion_left
      intro j hj
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    · intro k
      refine ⟨(Finset.range (k + 1)).isCompact_biUnion (fun j _ => hC_comp j), ?_⟩
      exact Set.iUnion₂_subset fun j _ => hCE j
    · intro m
      refine ⟨fun i j => π.real (bin m i ×ˢ bin m j),
        hasNormalBinMasses_of_coupling hfst hsnd m, fun k hk => ?_⟩
      have hCk : C k ⊆ K k := Set.subset_biUnion_of_mem (Finset.mem_range.mpr (by omega))
      have h1 : 1 - (1 / 2 : ℝ) ^ (k + 1) ≤ π.real (K k) := by
        have hlt := hC_mass k
        rw [hπE] at hlt
        have htoReal : (1 : ℝ) < π.real (C k) + (1 / 2 : ℝ) ^ (k + 1) := by
          have := ENNReal.toReal_strict_mono (by
            exact ENNReal.add_ne_top.mpr ⟨measure_ne_top π (C k), ENNReal.ofReal_ne_top⟩) hlt
          rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top π (C k)) ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (by positivity)] at this
          exact this
        have hmono : π.real (C k) ≤ π.real (K k) := measureReal_mono hCk (measure_ne_top _ _)
        linarith
      exact h1.trans (le_possibleMass_of_coupling hfst (K k) m)
  · rintro ⟨K, hK_mono, hK_comp, hall⟩
    classical
    choose w hw hpm using hall
    have hp_ex : ∀ m (i j : BinIndex m), ∃ z : ℝ × ℝ,
        z ∈ closure (bin m i) ×ˢ closure (bin m j) ∧
        (∀ k ≤ m, CellMeets (K k) m i j → z ∈ K k) := by
      intro m i j
      by_cases hex : ∃ k ≤ m, CellMeets (K k) m i j
      · let k₀ := Nat.find hex
        have hk₀ : k₀ ≤ m ∧ CellMeets (K k₀) m i j := Nat.find_spec hex
        obtain ⟨z, hz1, hz2⟩ := hk₀.2
        refine ⟨z, hz1, fun k hkm hcm => ?_⟩
        have hle : k₀ ≤ k := Nat.find_min' hex ⟨hkm, hcm⟩
        exact hK_mono hle hz2
      · obtain ⟨x, hx⟩ := bin_nonempty m i
        obtain ⟨y, hy⟩ := bin_nonempty m j
        exact ⟨(x, y), ⟨subset_closure hx, subset_closure hy⟩,
          fun k hkm hcm => absurd ⟨k, hkm, hcm⟩ hex⟩
    choose p hp_cell hp_K using hp_ex
    obtain ⟨π, L, hL_ne, hL_le, hL_tend, hfst, hsnd⟩ := exists_coupling_cluster w hw p hp_cell
    haveI : L.NeBot := hL_ne
    have hπK : ∀ k : ℕ, ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ (k + 1)) ≤ (π : Measure (ℝ × ℝ)) (K k) := by
      intro k
      have hclosed : IsClosed (K k) := (hK_comp k).1.isClosed
      have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hL_tend hclosed
      have hev : ∀ᶠ m in L, ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ (k + 1)) ≤
          ((approxProbMeasure m (hw m) (p m) : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) (K k) := by
        apply hL_le
        filter_upwards [eventually_ge_atTop k] with m hkm
        change ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ (k + 1)) ≤ approxMeasure m (w m) (p m) (K k)
        calc ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ (k + 1))
            ≤ ENNReal.ofReal (possibleMass (K k) m (w m)) :=
              ENNReal.ofReal_le_ofReal (hpm m k hkm)
          _ = ∑ i : BinIndex m, ∑ j : BinIndex m,
                ENNReal.ofReal (if CellMeets (K k) m i j then w m i j else 0) := by
              unfold possibleMass
              rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => by
                split_ifs
                · exact (hw m).1 i j
                · exact le_rfl)]
              apply Finset.sum_congr rfl; intro i _
              rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by
                split_ifs
                · exact (hw m).1 i j
                · exact le_rfl)]
          _ ≤ approxMeasure m (w m) (p m) (K k) := by
              simp only [approxMeasure, Measure.coe_finset_sum, Finset.sum_apply,
                Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hclosed.measurableSet]
              apply Finset.sum_le_sum; intro i _
              apply Finset.sum_le_sum; intro j _
              by_cases hcm : CellMeets (K k) m i j
              · simp [hcm, Set.indicator_of_mem (hp_K m i j k hkm hcm)]
              · simp [hcm]
      have hle_limsup : ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ (k + 1)) ≤
          L.limsup (fun m => ((approxProbMeasure m (hw m) (p m) :
            ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) (K k)) := by
        exact le_limsup_of_frequently_le hev.frequently (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
      exact hle_limsup.trans hlim
    have hπE_ge : (1 : ℝ≥0∞) ≤ (π : Measure (ℝ × ℝ)) E := by
      have htend : Tendsto (fun k : ℕ => ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ (k + 1))) atTop (𝓝 1) := by
        have h1 : Tendsto (fun k : ℕ => (1 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 (1 - 0)) := by
          refine tendsto_const_nhds.sub ?_
          exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (tendsto_add_atTop_nat 1)
        simp only [sub_zero] at h1
        simpa [Function.comp_def, ENNReal.ofReal_one] using
          (ENNReal.continuous_ofReal.tendsto 1).comp h1
      exact le_of_tendsto htend (Eventually.of_forall fun k =>
        (hπK k).trans (measure_mono (hK_comp k).2))
    exact ⟨(π : Measure (ℝ × ℝ)), hfst, hsnd, le_antisymm prob_le_one hπE_ge⟩

/-! ### Section 3: General Quantile Coupling Lemma -/

lemma volume_restrict_Ioo_map_shift {M : ℝ} (hM : 0 < M) :
    (volume.restrict (Set.Ioo 0 M)).map (fun u : ℝ => if u < M / 2 then u + M / 2 else u - M / 2) =
      volume.restrict (Set.Ioo 0 M) := by
  let T : ℝ → ℝ := fun u => if u < M / 2 then u + M / 2 else u - M / 2
  have hT_meas : Measurable T :=
    Measurable.ite measurableSet_Iio (measurable_id.add_const _) (measurable_id.sub_const _)
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hT_meas hs, Measure.restrict_apply (hT_meas hs), Measure.restrict_apply hs]
  have hsplit1 : T ⁻¹' s ∩ Set.Ioo 0 M =
      (T ⁻¹' s ∩ Set.Ioo 0 (M / 2)) ∪ (T ⁻¹' s ∩ Set.Ico (M / 2) M) := by
    ext u
    simp only [mem_inter_iff, mem_union, mem_Ioo, mem_Ico]
    constructor
    · rintro ⟨hu, h0, hM'⟩
      by_cases h : u < M / 2
      · left; exact ⟨hu, h0, h⟩
      · right; exact ⟨hu, le_of_not_gt h, hM'⟩
    · rintro (⟨hu, h0, h⟩ | ⟨hu, h, hM'⟩)
      · exact ⟨hu, h0, by linarith⟩
      · exact ⟨hu, by linarith, hM'⟩
  have hdisj1 : Disjoint (T ⁻¹' s ∩ Set.Ioo 0 (M / 2)) (T ⁻¹' s ∩ Set.Ico (M / 2) M) :=
    Set.disjoint_left.mpr fun u h1 h2 => by linarith [h1.2.2, h2.2.1]
  rw [hsplit1, measure_union hdisj1 ((hT_meas hs).inter measurableSet_Ico)]
  have hA : T ⁻¹' s ∩ Set.Ioo 0 (M / 2) = (fun u => u + M / 2) ⁻¹' (s ∩ Set.Ioo (M / 2) M) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Ioo, T]
    constructor
    · rintro ⟨hu, h0, h2⟩
      simp only [h2, ↓reduceIte] at hu
      exact ⟨hu, by linarith, by linarith⟩
    · rintro ⟨hu, h1, h2⟩
      have hlt : u < M / 2 := by linarith
      simp only [hlt, ↓reduceIte, and_true]
      exact ⟨hu, by linarith⟩
  have hB : T ⁻¹' s ∩ Set.Ico (M / 2) M = (fun u => u - M / 2) ⁻¹' (s ∩ Set.Ico 0 (M / 2)) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Ico, T]
    constructor
    · rintro ⟨hu, h1, h2⟩
      have hnlt : ¬ u < M / 2 := not_lt.mpr h1
      simp only [hnlt, ↓reduceIte] at hu
      exact ⟨hu, by linarith, by linarith⟩
    · rintro ⟨hu, h1, h2⟩
      have hnlt : ¬ u < M / 2 := by linarith
      simp only [hnlt, ↓reduceIte]
      exact ⟨hu, by linarith, by linarith⟩
  rw [hA, hB]
  have hvolA : volume ((fun u => u + M / 2) ⁻¹' (s ∩ Set.Ioo (M / 2) M)) =
      volume (s ∩ Set.Ioo (M / 2) M) :=
    MeasureTheory.measure_preimage_add_right (volume : Measure ℝ) (M / 2)
      (s ∩ Set.Ioo (M / 2) M)
  have hvolB : volume ((fun u => u - M / 2) ⁻¹' (s ∩ Set.Ico 0 (M / 2))) =
      volume (s ∩ Set.Ico 0 (M / 2)) := by
    have heq : (fun u : ℝ => u - M / 2) = (fun u => u + (-(M / 2))) := by ext u; ring
    rw [heq]
    exact MeasureTheory.measure_preimage_add_right (volume : Measure ℝ) (-(M / 2))
      (s ∩ Set.Ico 0 (M / 2))
  rw [hvolA, hvolB]
  have hvolB' : volume (s ∩ Set.Ico 0 (M / 2)) = volume (s ∩ Set.Ioo 0 (M / 2)) := by
    have hdiff : (s ∩ Set.Ico 0 (M / 2)) \ (s ∩ Set.Ioo 0 (M / 2)) ⊆ ({0} : Set ℝ) := by
      intro x hx
      simp only [mem_diff, mem_inter_iff, mem_Ico, mem_Ioo, mem_singleton_iff] at hx ⊢
      by_contra hne
      exact hx.2 ⟨hx.1.1, lt_of_le_of_ne hx.1.2.1 (Ne.symm hne), hx.1.2.2⟩
    have hsub : s ∩ Set.Ioo 0 (M / 2) ⊆ s ∩ Set.Ico 0 (M / 2) :=
      Set.inter_subset_inter_right s Set.Ioo_subset_Ico_self
    apply le_antisymm
    · calc volume (s ∩ Set.Ico 0 (M / 2))
          ≤ volume ((s ∩ Set.Ioo 0 (M / 2)) ∪ {0}) := by
            apply measure_mono; intro x hx
            by_cases h0 : x = 0
            · right; exact h0
            · left; exact ⟨hx.1, lt_of_le_of_ne hx.2.1 (Ne.symm h0), hx.2.2⟩
        _ ≤ volume (s ∩ Set.Ioo 0 (M / 2)) + volume ({0} : Set ℝ) := measure_union_le _ _
        _ = volume (s ∩ Set.Ioo 0 (M / 2)) := by simp
    · exact measure_mono hsub
  have hvolA' : volume (s ∩ Set.Ioo (M / 2) M) = volume (s ∩ Set.Ico (M / 2) M) := by
    have hsub : s ∩ Set.Ioo (M / 2) M ⊆ s ∩ Set.Ico (M / 2) M :=
      Set.inter_subset_inter_right s Set.Ioo_subset_Ico_self
    apply le_antisymm (measure_mono hsub)
    calc volume (s ∩ Set.Ico (M / 2) M)
        ≤ volume ((s ∩ Set.Ioo (M / 2) M) ∪ {M / 2}) := by
          apply measure_mono; intro x hx
          by_cases h0 : x = M / 2
          · right; exact h0
          · left; exact ⟨hx.1, lt_of_le_of_ne hx.2.1 (Ne.symm h0), hx.2.2⟩
      _ ≤ volume (s ∩ Set.Ioo (M / 2) M) + volume ({M / 2} : Set ℝ) := measure_union_le _ _
      _ = volume (s ∩ Set.Ioo (M / 2) M) := by simp
  rw [hvolB', hvolA', add_comm]
  have hdisj2 : Disjoint (s ∩ Set.Ioo 0 (M / 2)) (s ∩ Set.Ico (M / 2) M) :=
    Set.disjoint_left.mpr fun u h1 h2 => by linarith [h1.2.2, h2.2.1]
  rw [← measure_union hdisj2 (hs.inter measurableSet_Ico)]
  congr 1
  ext u
  simp only [mem_union, mem_inter_iff, mem_Ioo, mem_Ico]
  constructor
  · rintro (⟨hu, h0, h1⟩ | ⟨hu, h1, h2⟩)
    · exact ⟨hu, h0, by linarith⟩
    · exact ⟨hu, by linarith, h2⟩
  · rintro ⟨hu, h0, h2⟩
    by_cases h : u < M / 2
    · left; exact ⟨hu, h0, h⟩
    · right; exact ⟨hu, le_of_not_gt h, h2⟩

lemma quantile_coupling {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]
    {a : ℝ} (ha : 0 ≤ a) (hM : 0 < μ.real Set.univ)
    (hgap : ∀ x y : ℝ, x < y → y - x < a → μ.real (Set.Ioo x y) < μ.real Set.univ / 2) :
    ∃ π : Measure (ℝ × ℝ),
      π.map Prod.fst = μ ∧ π.map Prod.snd = μ ∧
      π {z : ℝ × ℝ | a ≤ |z.1 - z.2|}ᶜ = 0 ∧
      (∀ b : ℝ, 0 < b → μ (Set.Ioo (-b / 2) (b / 2))ᶜ = 0 →
        π (finiteStrip a b)ᶜ = 0) := by
  let M : ℝ := μ.real Set.univ
  let F : ℝ → ℝ := fun x => μ.real (Set.Iic x)
  have hF_mono : Monotone F := fun x y hxy => measureReal_mono (Set.Iic_subset_Iic.mpr hxy)
  have hF_top : Tendsto F atTop (𝓝 M) := by
    have h1 : Tendsto (fun n : ℕ => μ (Set.Iic (n : ℝ))) atTop (𝓝 (μ Set.univ)) := by
      have hunion : (⋃ n : ℕ, Set.Iic (n : ℝ)) = Set.univ := by
        ext x; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]; exact exists_nat_ge x
      rw [← hunion]
      exact tendsto_measure_iUnion_atTop (fun m n hmn => Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn))
    have h2 : Tendsto (fun n : ℕ => F (n : ℝ)) atTop (𝓝 M) := by
      have ht := (ENNReal.continuousAt_toReal (measure_ne_top μ Set.univ)).tendsto.comp h1
      simpa [F, M, Measure.real, Function.comp_def] using ht
    rw [Metric.tendsto_atTop] at h2 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h2 ε hε
    refine ⟨(N : ℝ), fun x hx => ?_⟩
    have hle1 : F (N : ℝ) ≤ F x := hF_mono hx
    have hle2 : F x ≤ M := measureReal_mono (Set.subset_univ _)
    have hN' := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at hN' ⊢
    constructor <;> linarith
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => μ (Set.Iic (-(n : ℝ)))) atTop (𝓝 0) := by
      have hempty : (⋂ n : ℕ, Set.Iic (-(n : ℝ))) = ∅ := by
        ext x
        simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false, not_forall, not_le]
        obtain ⟨n, hn⟩ := exists_nat_gt (-x)
        exact ⟨n, by linarith⟩
      rw [← measure_empty (μ := μ), ← hempty]
      apply tendsto_measure_iInter_atTop
      · intro n; exact measurableSet_Iic.nullMeasurableSet
      · intro m n hmn; exact Set.Iic_subset_Iic.mpr (neg_le_neg (Nat.cast_le.mpr hmn))
      · exact ⟨0, measure_ne_top _ _⟩
    have h2 : Tendsto (fun n : ℕ => F (-(n : ℝ))) atTop (𝓝 0) := by
      have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
      simpa [F, Measure.real, Function.comp_def] using ht
    rw [Metric.tendsto_nhds]
    rw [Metric.tendsto_atTop] at h2
    intro ε hε
    rw [Filter.eventually_atBot]
    obtain ⟨N, hN⟩ := h2 ε hε
    refine ⟨-(N : ℝ), fun x hx => ?_⟩
    have hle : F x ≤ F (-(N : ℝ)) := hF_mono hx
    have hnn : 0 ≤ F x := ENNReal.toReal_nonneg
    have hnnN : 0 ≤ F (-(N : ℝ)) := ENNReal.toReal_nonneg
    have hN' := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnnN] at hN'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    have hright : ContinuousWithinAt F (Set.Ici x) x := by
      have hseq : ∀ u : ℕ → ℝ, (∀ n, x ≤ u n) → Tendsto u atTop (𝓝 x) →
          Tendsto (fun n => F (u n)) atTop (𝓝 (F x)) := by
        intro u hu hlim
        have h1 : Tendsto (fun n : ℕ => μ (Set.Iic (x + 1 / ((n : ℝ) + 1)))) atTop (𝓝 (μ (Set.Iic x))) := by
          have hinter : (⋂ n : ℕ, Set.Iic (x + 1 / ((n : ℝ) + 1))) = Set.Iic x := by
            ext t
            simp only [mem_iInter, mem_Iic]
            constructor
            · intro h
              by_contra hlt
              push_neg at hlt
              obtain ⟨n, hn⟩ := exists_nat_gt (1 / (t - x))
              have hpos : 0 < t - x := sub_pos.mpr hlt
              have hinv : 1 / ((n : ℝ) + 1) < t - x := by
                rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
                rw [div_lt_iff₀ hpos] at hn
                linarith
              linarith [h n]
            · intro ht n; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
          rw [← hinter]
          exact tendsto_measure_iInter_atTop
            (s := fun n : ℕ => Set.Iic (x + 1 / ((n : ℝ) + 1)))
            (fun n => measurableSet_Iic.nullMeasurableSet)
            (fun m n hmn => Set.Iic_subset_Iic.mpr (by
              have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
                one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
              linarith))
            ⟨0, measure_ne_top _ _⟩
        have h2 : Tendsto (fun n : ℕ => F (x + 1 / ((n : ℝ) + 1))) atTop (𝓝 (F x)) := by
          have ht := (ENNReal.continuousAt_toReal (measure_ne_top μ (Set.Iic x))).tendsto.comp h1
          simpa [F, Measure.real, Function.comp_def] using ht
        rw [Metric.tendsto_atTop] at h2 ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := h2 ε hε
        have hN' := hN N le_rfl
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hF_mono (by linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity])))] at hN'
        obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim) (1 / ((N : ℝ) + 1)) (by positivity)
        refine ⟨K, fun n hn => ?_⟩
        have hdist := hK n hn
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hu n))] at hdist
        have hle1 : F x ≤ F (u n) := hF_mono (hu n)
        have hle2 : F (u n) ≤ F (x + 1 / ((N : ℝ) + 1)) := hF_mono (by linarith)
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]
        linarith
      rw [continuousWithinAt_iff_continuousAt_restrict _ (Set.mem_Ici.mpr le_rfl)]
      exact (tendsto_nhds_iff_seq_tendsto.mpr fun u hu => by
        have hu' : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 x) :=
          (continuous_subtype_val.tendsto ⟨x, le_rfl⟩).comp hu
        exact hseq (fun n => (u n : ℝ)) (fun n => (u n).2) hu')
    have hleft : ContinuousWithinAt F (Set.Iic x) x := by
      have h1 : Tendsto (fun n : ℕ => μ (Set.Iic (x - 1 / ((n : ℝ) + 1)))) atTop (𝓝 (μ (Set.Iio x))) := by
        have hunion : (⋃ n : ℕ, Set.Iic (x - 1 / ((n : ℝ) + 1))) = Set.Iio x := by
          ext t
          simp only [mem_iUnion, mem_Iic, mem_Iio]
          constructor
          · rintro ⟨n, hn⟩; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
          · intro ht
            obtain ⟨n, hn⟩ := exists_nat_gt (1 / (x - t))
            have hpos : 0 < x - t := sub_pos.mpr ht
            have hinv : 1 / ((n : ℝ) + 1) < x - t := by
              rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
              rw [div_lt_iff₀ hpos] at hn
              linarith
            exact ⟨n, by linarith⟩
        rw [← hunion]
        apply tendsto_measure_iUnion_atTop
        intro m n hmn
        apply Set.Iic_subset_Iic.mpr
        have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
        linarith
      rw [measure_congr (Iio_ae_eq_Iic (μ := μ))] at h1
      have h2 : Tendsto (fun n : ℕ => F (x - 1 / ((n : ℝ) + 1))) atTop (𝓝 (F x)) := by
        have ht := (ENNReal.continuousAt_toReal (measure_ne_top μ (Set.Iic x))).tendsto.comp h1
        simpa [F, Measure.real, Function.comp_def] using ht
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h2) ε hε
      refine ⟨1 / ((N : ℝ) + 1), by positivity, fun y hy hdist => ?_⟩
      have hN' := hN N le_rfl
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hF_mono (by linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity])))] at hN'
      have hy' : y ≤ x := hy
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy')] at hdist
      have hle1 : F y ≤ F x := hF_mono hy'
      have hle2 : F (x - 1 / ((N : ℝ) + 1)) ≤ F y := hF_mono (by linarith)
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle1)]
      linarith
    exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
  let Q : ℝ → ℝ := fun u => sInf {x : ℝ | u ≤ F x}
  have hQ_ne : ∀ u, u < M → {x : ℝ | u ≤ F x}.Nonempty := by
    intro u hu
    obtain ⟨x, hx⟩ := (Metric.tendsto_atTop.mp hF_top) (M - u) (sub_pos.mpr hu)
    refine ⟨x, ?_⟩
    have := hx x le_rfl
    rw [Real.dist_eq, abs_lt] at this
    change u ≤ F x
    linarith
  have hQ_bdd : ∀ u, 0 < u → BddBelow {x : ℝ | u ≤ F x} := by
    intro u hu
    obtain ⟨x₀, hx₀⟩ := Filter.eventually_atBot.mp (Metric.tendsto_nhds.mp hF_bot u hu)
    refine ⟨x₀, fun y hy => ?_⟩
    by_contra hlt
    push_neg at hlt
    have := hx₀ y hlt.le
    have hnn : 0 ≤ F y := ENNReal.toReal_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at this
    have hy' : u ≤ F y := hy
    linarith
  have hQ_le_iff : ∀ u ∈ Set.Ioo 0 M, ∀ x : ℝ, Q u ≤ x ↔ u ≤ F x := by
    intro u hu x
    constructor
    · intro hle
      have hFQ : u ≤ F (Q u) := by
        by_contra hlt
        push_neg at hlt
        have hopen : IsOpen (F ⁻¹' Set.Iio u) := isOpen_Iio.preimage hF_cont
        obtain ⟨ε, hε_pos, hε⟩ := Metric.isOpen_iff.mp hopen (Q u) hlt
        have hmem := Real.lt_sInf_add_pos (hQ_ne u hu.2) hε_pos
        obtain ⟨y, hy_mem, hy_lt⟩ := exists_lt_of_csInf_lt (hQ_ne u hu.2) (by linarith : Q u < Q u + ε)
        have hdist : dist y (Q u) < ε := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le (hQ_bdd u hu.1) hy_mem))]
          linarith
        have : F y < u := hε hdist
        linarith [hy_mem.out]
      exact hFQ.trans (hF_mono hle)
    · intro hle
      exact csInf_le (hQ_bdd u hu.1) hle
  have hFQ_eq : ∀ u ∈ Set.Ioo 0 M, F (Q u) = u := by
    intro u hu
    apply le_antisymm
    · by_contra hgt
      push_neg at hgt
      have hopen : IsOpen (F ⁻¹' Set.Ioi u) := isOpen_Ioi.preimage hF_cont
      obtain ⟨ε, hε_pos, hε⟩ := Metric.isOpen_iff.mp hopen (Q u) hgt
      have hmem : Q u - ε / 2 ∈ {x : ℝ | u ≤ F x} := by
        have hdist : dist (Q u - ε / 2) (Q u) < ε := by
          rw [Real.dist_eq]
          have : Q u - ε / 2 - Q u = -(ε / 2) := by ring
          rw [this, abs_neg, abs_of_pos (by linarith)]
          linarith
        have hlt_u : u < F (Q u - ε / 2) := hε hdist
        exact hlt_u.le
      have := csInf_le (hQ_bdd u hu.1) hmem
      linarith
    · exact (hQ_le_iff u hu (Q u)).mp le_rfl
  have hQ_mono : MonotoneOn Q (Set.Ioo 0 M) := by
    intro u hu v hv huv
    exact (hQ_le_iff u hu (Q v)).mpr (huv.trans (hFQ_eq v hv).ge)
  let Q0 : ℝ → ℝ := fun u => if u ∈ Set.Ioo 0 M then Q u else 0
  have hQ0_meas : Measurable Q0 := by
    apply measurable_of_Iic
    intro x
    have heq : Q0 ⁻¹' Set.Iic x =
        (Set.Ioo 0 M ∩ Set.Iic (F x)) ∪ ((Set.Ioo 0 M)ᶜ ∩ {u : ℝ | (0 : ℝ) ≤ x}) := by
      ext u
      simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, mem_setOf_eq, Q0]
      by_cases hu : u ∈ Set.Ioo 0 M
      · simp [hu, hQ_le_iff u hu x]
      · simp [hu]
    rw [heq]
    exact (measurableSet_Ioo.inter measurableSet_Iic).union
      (measurableSet_Ioo.compl.inter (MeasurableSet.const (0 ≤ x)))
  let lam : Measure ℝ := volume.restrict (Set.Ioo 0 M)
  let T : ℝ → ℝ := fun u => if u < M / 2 then u + M / 2 else u - M / 2
  have hT_meas : Measurable T :=
    Measurable.ite measurableSet_Iio (measurable_id.add_const _) (measurable_id.sub_const _)
  have hlam_T : lam.map T = lam := volume_restrict_Ioo_map_shift hM
  have hlam_Q0 : lam.map Q0 = μ := by
    haveI : IsFiniteMeasure (lam.map Q0) := by
      haveI : IsFiniteMeasure lam := ⟨by
        simp [lam, Real.volume_Ioo]⟩
      exact Measure.isFiniteMeasure_map lam Q0
    apply Measure.ext_of_Iic
    intro x
    rw [Measure.map_apply hQ0_meas measurableSet_Iic, Measure.restrict_apply (hQ0_meas measurableSet_Iic)]
    have hset : Q0 ⁻¹' Set.Iic x ∩ Set.Ioo 0 M = Set.Ioo 0 M ∩ Set.Iic (F x) := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, Q0]
      constructor
      · rintro ⟨hle, hu⟩
        simp only [hu, ↓reduceIte] at hle
        exact ⟨hu, (hQ_le_iff u hu x).mp hle⟩
      · rintro ⟨hu, hle⟩
        simp only [hu, ↓reduceIte, and_true]
        exact (hQ_le_iff u hu x).mpr hle
    rw [hset]
    have hF_nn : 0 ≤ F x := ENNReal.toReal_nonneg
    have hF_le : F x ≤ M := measureReal_mono (Set.subset_univ _)
    have hvol : volume (Set.Ioo 0 M ∩ Set.Iic (F x)) = ENNReal.ofReal (F x) := by
      have h1 : Set.Ioo 0 (F x) ⊆ Set.Ioo 0 M ∩ Set.Iic (F x) :=
        fun u hu => ⟨⟨hu.1, lt_of_lt_of_le hu.2 hF_le⟩, hu.2.le⟩
      have h2 : Set.Ioo 0 M ∩ Set.Iic (F x) ⊆ Set.Ioc 0 (F x) :=
        fun u hu => ⟨hu.1.1, hu.2⟩
      apply le_antisymm
      · exact (measure_mono h2).trans (by rw [Real.volume_Ioc, sub_zero])
      · exact (by rw [Real.volume_Ioo, sub_zero] : ENNReal.ofReal (F x) = volume (Set.Ioo 0 (F x))).le.trans
          (measure_mono h1)
    rw [hvol]
    exact ENNReal.ofReal_toReal (measure_ne_top μ (Set.Iic x))
  let Φ : ℝ → ℝ × ℝ := fun u => (Q0 u, Q0 (T u))
  have hΦ_meas : Measurable Φ := hQ0_meas.prodMk (hQ0_meas.comp hT_meas)
  let π : Measure (ℝ × ℝ) := lam.map Φ
  have hfst : π.map Prod.fst = μ := by
    rw [Measure.map_map measurable_fst hΦ_meas]
    exact hlam_Q0
  have hsnd : π.map Prod.snd = μ := by
    rw [Measure.map_map measurable_snd hΦ_meas]
    have heq : Prod.snd ∘ Φ = Q0 ∘ T := rfl
    rw [heq, ← Measure.map_map hQ0_meas hT_meas, hlam_T, hlam_Q0]
  have hgap_meas : MeasurableSet {z : ℝ × ℝ | a ≤ |z.1 - z.2|} :=
    measurableSet_le measurable_const (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
  have hstrip_meas : ∀ b : ℝ, MeasurableSet (finiteStrip a b) := fun b =>
    (measurableSet_le measurable_const
      (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable).inter
    (measurableSet_le (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
      measurable_const)
  have hsep : ∀ u ∈ Set.Ioo 0 M, u ≠ M / 2 → a ≤ |Q0 u - Q0 (T u)| := by
    intro u hu hne
    have hTu : T u ∈ Set.Ioo 0 M := by
      dsimp only [T]
      split_ifs with h
      · exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      · have hgt : M / 2 < u := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hne)
        exact ⟨by linarith, by linarith [hu.2]⟩
    simp only [Q0, hu, hTu, ↓reduceIte]
    have hdiff_F : |F (Q (T u)) - F (Q u)| = M / 2 := by
      rw [hFQ_eq (T u) hTu, hFQ_eq u hu]
      dsimp only [T]
      split_ifs with h
      · rw [show u + M / 2 - u = M / 2 by ring, abs_of_pos (by linarith)]
      · rw [show u - M / 2 - u = -(M / 2) by ring, abs_neg, abs_of_pos (by linarith)]
    by_contra hlt
    push_neg at hlt
    rcases lt_trichotomy (Q u) (Q (T u)) with h1 | h1 | h1
    · have hw : Q (T u) - Q u < a := by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h1)] at hlt; exact hlt
      have hIoo : μ.real (Set.Ioo (Q u) (Q (T u))) = F (Q (T u)) - F (Q u) := by
        have hunion : Set.Iic (Q u) ∪ Set.Ioc (Q u) (Q (T u)) = Set.Iic (Q (T u)) :=
          Set.Iic_union_Ioc_eq_Iic h1.le
        have hdisj : Disjoint (Set.Iic (Q u)) (Set.Ioc (Q u) (Q (T u))) :=
          Set.disjoint_left.mpr fun t ht1 ht2 => by linarith [ht1.out, ht2.1]
        have h1' : F (Q u) + μ.real (Set.Ioc (Q u) (Q (T u))) = F (Q (T u)) := by
          dsimp only [F]
          rw [← measureReal_union hdisj measurableSet_Ioc, hunion]
        have h2' : μ.real (Set.Ioo (Q u) (Q (T u))) = μ.real (Set.Ioc (Q u) (Q (T u))) := by
          rw [Measure.real, measure_congr Ioo_ae_eq_Ioc, Measure.real]
        linarith
      have hlt_M := hgap (Q u) (Q (T u)) h1 hw
      rw [hIoo] at hlt_M
      have hpos : 0 ≤ F (Q (T u)) - F (Q u) := sub_nonneg.mpr (hF_mono h1.le)
      rw [abs_of_nonneg hpos] at hdiff_F
      linarith
    · rw [h1, sub_self, abs_zero] at hdiff_F
      linarith
    · have hw : Q u - Q (T u) < a := by
        rw [abs_of_pos (sub_pos.mpr h1)] at hlt; exact hlt
      have hIoo : μ.real (Set.Ioo (Q (T u)) (Q u)) = F (Q u) - F (Q (T u)) := by
        have hunion : Set.Iic (Q (T u)) ∪ Set.Ioc (Q (T u)) (Q u) = Set.Iic (Q u) :=
          Set.Iic_union_Ioc_eq_Iic h1.le
        have hdisj : Disjoint (Set.Iic (Q (T u))) (Set.Ioc (Q (T u)) (Q u)) :=
          Set.disjoint_left.mpr fun t ht1 ht2 => by linarith [ht1.out, ht2.1]
        have h1' : F (Q (T u)) + μ.real (Set.Ioc (Q (T u)) (Q u)) = F (Q u) := by
          dsimp only [F]
          rw [← measureReal_union hdisj measurableSet_Ioc, hunion]
        have h2' : μ.real (Set.Ioo (Q (T u)) (Q u)) = μ.real (Set.Ioc (Q (T u)) (Q u)) := by
          rw [Measure.real, measure_congr Ioo_ae_eq_Ioc, Measure.real]
        linarith
      have hlt_M := hgap (Q (T u)) (Q u) h1 hw
      rw [hIoo] at hlt_M
      have hpos : 0 ≤ F (Q u) - F (Q (T u)) := sub_nonneg.mpr (hF_mono h1.le)
      rw [abs_sub_comm, abs_of_nonneg hpos] at hdiff_F
      linarith
  refine ⟨π, hfst, hsnd, ?_, ?_⟩
  · rw [Measure.map_apply hΦ_meas hgap_meas.compl, Measure.restrict_apply (hΦ_meas hgap_meas.compl)]
    have hsub : Φ ⁻¹' {z : ℝ × ℝ | a ≤ |z.1 - z.2|}ᶜ ∩ Set.Ioo 0 M ⊆ ({M / 2} : Set ℝ) := by
      intro u hu
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_setOf_eq, mem_singleton_iff] at hu ⊢
      by_contra hne
      exact hu.1 (hsep u hu.2 hne)
    exact measure_mono_null hsub (by simp)
  · intro b hb hsupp
    rw [Measure.map_apply hΦ_meas (hstrip_meas b).compl,
      Measure.restrict_apply (hΦ_meas (hstrip_meas b).compl)]
    have hF_lo : F (-b / 2) = 0 := by
      have hsub : Set.Iic (-b / 2) ⊆ (Set.Ioo (-b / 2) (b / 2))ᶜ :=
        fun x hx hmem => by linarith [hx.out, hmem.1]
      have h0 : μ (Set.Iic (-b / 2)) = 0 := measure_mono_null hsub hsupp
      simp [F, Measure.real, h0]
    have hF_hi : F (b / 2) = M := by
      have hsub : (Set.Iic (b / 2))ᶜ ⊆ (Set.Ioo (-b / 2) (b / 2))ᶜ :=
        fun x hx hmem => hx hmem.2.le
      have h0 : μ (Set.Iic (b / 2))ᶜ = 0 := measure_mono_null hsub hsupp
      have hsum : μ.real (Set.Iic (b / 2)) + μ.real (Set.Iic (b / 2))ᶜ = M := by
        rw [← measureReal_union disjoint_compl_right measurableSet_Iic.compl, Set.union_compl_self]
      simp only [Measure.real, h0, ENNReal.toReal_zero, add_zero] at hsum
      exact hsum
    have hQ_range : ∀ u ∈ Set.Ioo 0 M, Q0 u ∈ Set.Icc (-b / 2) (b / 2) := by
      intro u hu
      simp only [Q0, hu, ↓reduceIte, mem_Icc]
      constructor
      · by_contra hlt
        push_neg at hlt
        have := (hQ_le_iff u hu (-b / 2)).mp hlt.le
        linarith [hu.1, hF_lo]
      · exact (hQ_le_iff u hu (b / 2)).mpr (by linarith [hu.2, hF_hi])
    have hsub : Φ ⁻¹' (finiteStrip a b)ᶜ ∩ Set.Ioo 0 M ⊆ ({M / 2} : Set ℝ) := by
      intro u hu
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_singleton_iff] at hu ⊢
      by_contra hne
      apply hu.1
      have hTu : T u ∈ Set.Ioo 0 M := by
        dsimp only [T]
        split_ifs with h
        · exact ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩
        · have hgt : M / 2 < u := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hne)
          exact ⟨by linarith, by linarith [hu.2.2]⟩
      have h1 := hQ_range u hu.2
      have h2 := hQ_range (T u) hTu
      refine ⟨hsep u hu.2 hne, ?_⟩
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    exact measure_mono_null hsub (by simp)

/-! ### Section 4: Conjuncts 3, 4, 6 -/

lemma conjunct3 : ∃! a : ℝ, 0 < a ∧ centerMass a = 1 / 2 := by
  have h0 : centerMass 0 = 0 := centerMass_zero
  have h1 : ∃ R : ℝ, 0 < R ∧ 1 / 2 < centerMass R := by
    obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp centerMass_tendsto_one) (1 / 2) (by norm_num)
    refine ⟨max R₀ 1, by positivity, ?_⟩
    have h := hR₀ (max R₀ 1) (le_max_left _ _)
    rw [Real.dist_eq, abs_lt] at h
    linarith
  obtain ⟨R, hR_pos, hR_gt⟩ := h1
  have hivt := intermediate_value_Icc hR_pos.le centerMass_continuous.continuousOn
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (centerMass 0) (centerMass R) := by
    rw [h0]; exact ⟨by norm_num, hR_gt.le⟩
  obtain ⟨a, ha_Icc, ha_eq⟩ := hivt hmem
  have ha_pos : 0 < a := by
    rcases ha_Icc.1.eq_or_lt with heq | hlt
    · rw [← heq, h0] at ha_eq; norm_num at ha_eq
    · exact hlt
  refine ⟨a, ⟨ha_pos, ha_eq⟩, ?_⟩
  rintro b ⟨hb_pos, hb_eq⟩
  rcases lt_trichotomy b a with hlt | heq | hgt
  · have := centerMass_strictMonoOn hb_pos.le ha_pos.le hlt
    linarith
  · exact heq
  · have := centerMass_strictMonoOn ha_pos.le hb_pos.le hgt
    linarith

lemma conjunct4 :
    ∀ a : ℝ, 0 ≤ a → (SupportsCoupling (openEndedStrip a) ↔ centerMass a ≤ 1 / 2) := by
  intro a ha
  constructor
  · rintro ⟨π, hfst, hsnd, hπE⟩
    haveI : IsProbabilityMeasure π := isProbabilityMeasure_of_coupling hfst
    have hE_meas : MeasurableSet (openEndedStrip a) :=
      measurableSet_le measurable_const
        (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
    let S1 : Set (ℝ × ℝ) := Set.Ioo (-a / 2) (a / 2) ×ˢ Set.univ
    let S2 : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (-a / 2) (a / 2)
    have hdisj : Disjoint (S1 ∩ openEndedStrip a) (S2 ∩ openEndedStrip a) := by
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ ⟨hx, hE⟩ ⟨hy, _⟩
      have hx' : -a / 2 < x ∧ x < a / 2 := hx.1
      have hy' : -a / 2 < y ∧ y < a / 2 := hy.2
      have hlt : |x - y| < a := by
        rw [abs_lt]; constructor <;> linarith
      linarith [hE.out]
    have hπ1 : π.real (S1 ∩ openEndedStrip a) = centerMass a := by
      have hcompl : π (openEndedStrip a)ᶜ = 0 := by
        rw [measure_compl hE_meas (measure_ne_top π _), measure_univ, hπE, tsub_self]
      have hdiff : π (S1 \ (S1 ∩ openEndedStrip a)) = 0 :=
        measure_mono_null (fun z hz => fun h => hz.2 ⟨hz.1, h⟩) hcompl
      have heq : π (S1 ∩ openEndedStrip a) = π S1 := by
        have := measure_diff_null (s := S1) hdiff
        rwa [Set.diff_diff_right_self, Set.inter_eq_right.mpr Set.inter_subset_left] at this
      have hS1 : π S1 = standardNormal (Set.Ioo (-a / 2) (a / 2)) := by
        have hpre : Prod.fst ⁻¹' Set.Ioo (-a / 2) (a / 2) = S1 := Set.prod_univ.symm
        rw [← hfst, Measure.map_apply measurable_fst measurableSet_Ioo, hpre]
      simp [Measure.real, heq, hS1, centerMass]
    have hπ2 : π.real (S2 ∩ openEndedStrip a) = centerMass a := by
      have hcompl : π (openEndedStrip a)ᶜ = 0 := by
        rw [measure_compl hE_meas (measure_ne_top π _), measure_univ, hπE, tsub_self]
      have hdiff : π (S2 \ (S2 ∩ openEndedStrip a)) = 0 :=
        measure_mono_null (fun z hz => fun h => hz.2 ⟨hz.1, h⟩) hcompl
      have heq : π (S2 ∩ openEndedStrip a) = π S2 := by
        have := measure_diff_null (s := S2) hdiff
        rwa [Set.diff_diff_right_self, Set.inter_eq_right.mpr Set.inter_subset_left] at this
      have hS2 : π S2 = standardNormal (Set.Ioo (-a / 2) (a / 2)) := by
        have hpre : Prod.snd ⁻¹' Set.Ioo (-a / 2) (a / 2) = S2 := Set.univ_prod.symm
        rw [← hsnd, Measure.map_apply measurable_snd measurableSet_Ioo, hpre]
      simp [Measure.real, heq, hS2, centerMass]
    have hsum : π.real ((S1 ∩ openEndedStrip a) ∪ (S2 ∩ openEndedStrip a)) ≤ 1 := by
      rw [← probReal_univ (μ := π)]
      exact measureReal_mono (Set.subset_univ _)
    rw [measureReal_union hdisj ((MeasurableSet.univ.prod measurableSet_Ioo).inter hE_meas),
      hπ1, hπ2] at hsum
    linarith
  · intro hcm
    haveI : IsProbabilityMeasure standardNormal := standardNormal_prob
    obtain ⟨π, hfst, hsnd, hnull, -⟩ := quantile_coupling (μ := standardNormal) ha
      (by rw [probReal_univ]; norm_num) (fun x y hxy hw => by
        rw [probReal_univ]
        exact (standardNormal_Ioo_lt_centerMass hxy hw).trans_le hcm)
    haveI : IsProbabilityMeasure π := isProbabilityMeasure_of_coupling hfst
    have hE_meas : MeasurableSet (openEndedStrip a) :=
      measurableSet_le measurable_const
        (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
    refine ⟨π, hfst, hsnd, ?_⟩
    have hcompl : π (openEndedStrip a)ᶜ = 0 := hnull
    have hsum := measure_add_measure_compl (μ := π) hE_meas
    rw [hcompl, add_zero, measure_univ] at hsum
    exact hsum

lemma conjunct6 :
    ∀ a b : ℝ, 0 ≤ a → a < b → SupportsCoupling (finiteStrip a b) →
      2 * centerMass a + 2 * rightTail (b + a / 2) ≤ 1 := by
  intro a b ha hab ⟨π, hfst, hsnd, hπE⟩
  haveI : IsProbabilityMeasure π := isProbabilityMeasure_of_coupling hfst
  have hE_meas : MeasurableSet (finiteStrip a b) :=
    (measurableSet_le measurable_const
      (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable).inter
    (measurableSet_le (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
      measurable_const)
  have hcompl : π (finiteStrip a b)ᶜ = 0 := by
    rw [measure_compl hE_meas (measure_ne_top π _), measure_univ, hπE, tsub_self]
  let E := finiteStrip a b
  let S1 : Set (ℝ × ℝ) := Set.Ioo (-a / 2) (a / 2) ×ˢ Set.univ
  let S2 : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (-a / 2) (a / 2)
  let S3 : Set (ℝ × ℝ) := Set.Ioi (b + a / 2) ×ˢ Set.univ
  let S4 : Set (ℝ × ℝ) := Set.Iio (-(b + a / 2)) ×ˢ Set.univ
  have hcap : ∀ S : Set (ℝ × ℝ), π (S ∩ E) = π S := by
    intro S
    have hdiff : π (S \ (S ∩ E)) = 0 :=
      measure_mono_null (fun z hz => fun h => hz.2 ⟨hz.1, h⟩) hcompl
    have := measure_diff_null (s := S) hdiff
    rwa [Set.diff_diff_right_self, Set.inter_eq_right.mpr Set.inter_subset_left] at this
  have hπ1 : π.real (S1 ∩ E) = centerMass a := by
    unfold centerMass
    simp only [Measure.real, hcap S1]
    have hpre : Prod.fst ⁻¹' Set.Ioo (-a / 2) (a / 2) = S1 := Set.prod_univ.symm
    rw [← hfst, Measure.map_apply measurable_fst measurableSet_Ioo, hpre]
  have hπ2 : π.real (S2 ∩ E) = centerMass a := by
    unfold centerMass
    simp only [Measure.real, hcap S2]
    have hpre : Prod.snd ⁻¹' Set.Ioo (-a / 2) (a / 2) = S2 := Set.univ_prod.symm
    rw [← hsnd, Measure.map_apply measurable_snd measurableSet_Ioo, hpre]
  have hπ3 : π.real (S3 ∩ E) = rightTail (b + a / 2) := by
    unfold rightTail
    simp only [Measure.real, hcap S3]
    have hpre : Prod.fst ⁻¹' Set.Ioi (b + a / 2) = S3 := Set.prod_univ.symm
    rw [← hfst, Measure.map_apply measurable_fst measurableSet_Ioi, hpre]
  have hπ4 : π.real (S4 ∩ E) = rightTail (b + a / 2) := by
    rw [← standardNormal_Iio_neg_eq_rightTail (b + a / 2)]
    simp only [Measure.real, hcap S4]
    have hpre : Prod.fst ⁻¹' Set.Iio (-(b + a / 2)) = S4 := Set.prod_univ.symm
    rw [← hfst, Measure.map_apply measurable_fst measurableSet_Iio, hpre]
  have h13 : Disjoint (S1 ∩ E) (S3 ∩ E) := Set.disjoint_left.mpr fun ⟨x, _⟩ h1 h3 => by
    linarith [h1.1.1.2, h3.1.1.out]
  have h14 : Disjoint (S1 ∩ E) (S4 ∩ E) := Set.disjoint_left.mpr fun ⟨x, _⟩ h1 h4 => by
    linarith [h1.1.1.1, h4.1.1.out]
  have h34 : Disjoint (S3 ∩ E) (S4 ∩ E) := Set.disjoint_left.mpr fun ⟨x, _⟩ h3 h4 => by
    linarith [h3.1.1.out, h4.1.1.out]
  have h12 : Disjoint (S1 ∩ E) (S2 ∩ E) := Set.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 => by
    have hlt : |x - y| < a := by rw [abs_lt]; constructor <;> linarith [h1.1.1.1, h1.1.1.2, h2.1.2.1, h2.1.2.2]
    linarith [h1.2.1]
  have h32 : Disjoint (S3 ∩ E) (S2 ∩ E) := Set.disjoint_left.mpr fun ⟨x, y⟩ h3 h2 => by
    have hgt : b < |x - y| := by
      have : b < x - y := by linarith [h3.1.1.out, h2.1.2.2]
      exact lt_of_lt_of_le this (le_abs_self _)
    linarith [h3.2.2]
  have h42 : Disjoint (S4 ∩ E) (S2 ∩ E) := Set.disjoint_left.mpr fun ⟨x, y⟩ h4 h2 => by
    have hgt : b < |x - y| := by
      have : b < y - x := by linarith [h4.1.1.out, h2.1.2.1]
      rw [abs_sub_comm]
      exact lt_of_lt_of_le this (le_abs_self _)
    linarith [h4.2.2]
  have hm1 : MeasurableSet (S1 ∩ E) := (measurableSet_Ioo.prod MeasurableSet.univ).inter hE_meas
  have hm2 : MeasurableSet (S2 ∩ E) := (MeasurableSet.univ.prod measurableSet_Ioo).inter hE_meas
  have hm3 : MeasurableSet (S3 ∩ E) := (measurableSet_Ioi.prod MeasurableSet.univ).inter hE_meas
  have hm4 : MeasurableSet (S4 ∩ E) := (measurableSet_Iio.prod MeasurableSet.univ).inter hE_meas
  have hle : π.real (((S1 ∩ E) ∪ (S2 ∩ E)) ∪ ((S3 ∩ E) ∪ (S4 ∩ E))) ≤ 1 := by
    rw [← probReal_univ (μ := π)]
    exact measureReal_mono (Set.subset_univ _)
  rw [measureReal_union (Disjoint.union_left (Disjoint.union_right h13 h14)
      (Disjoint.union_right h32.symm h42.symm)) (hm3.union hm4),
    measureReal_union h12 hm2, measureReal_union h34 hm4, hπ1, hπ2, hπ3, hπ4] at hle
  linarith

/-! ### Section 5: Tail alternating series, Conjunct 7, Conjunct 5 -/

lemma summable_phi_shift {a : ℝ} (ha : 0 < a) (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun k : ℕ => phi (x + (k : ℝ) * a)) := by
  have hgeom : Summable (fun k : ℕ => phi 0 * (Real.exp (-(a ^ 2 / 2))) ^ k) := by
    apply Summable.mul_left
    apply summable_geometric_of_lt_one (by positivity)
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  apply Summable.of_nonneg_of_le (fun k => phi_nonneg _) _ hgeom
  intro k
  unfold phi gaussianPDFReal
  have hc : 0 ≤ (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ := by positivity
  simp only [sub_zero, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
  rw [← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ hc
  apply Real.exp_le_exp.mpr
  have hk_le : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hk : k ≤ k * k := Nat.le_mul_self k
    have hk' : (k : ℝ) ≤ (k * k : ℕ) := Nat.cast_le.mpr hk
    push_cast at hk'
    nlinarith
  have hka : (k : ℝ) * a ^ 2 ≤ (x + (k : ℝ) * a) ^ 2 := by
    have h1 : 0 ≤ x * ((k : ℝ) * a) := mul_nonneg hx (mul_nonneg (Nat.cast_nonneg k) ha.le)
    have h2 : (k : ℝ) * a ^ 2 ≤ ((k : ℝ) * a) ^ 2 := by
      have : ((k : ℝ) * a) ^ 2 = (k : ℝ) ^ 2 * a ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hk_le (sq_nonneg a)
    nlinarith [sq_nonneg x]
  norm_num
  linarith

noncomputable def altTail (a x : ℝ) : ℝ :=
  ∑' n : ℕ, (phi (x + (2 * n : ℕ) * a) - phi (x + (2 * n + 1 : ℕ) * a))

lemma altTail_term_nonneg {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ phi (x + (2 * n : ℕ) * a) - phi (x + (2 * n + 1 : ℕ) * a) := by
  have hle : |x + (2 * n : ℕ) * a| ≤ |x + (2 * n + 1 : ℕ) * a| := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    push_cast
    linarith
  linarith [phi_le_of_abs_le hle]

lemma altTail_nonneg {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : 0 ≤ altTail a x :=
  tsum_nonneg (altTail_term_nonneg ha hx)

lemma altTail_add_shift {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    altTail a x + altTail a (x + a) = phi x := by
  have hsum : Summable (fun k : ℕ => phi (x + (k : ℝ) * a)) := summable_phi_shift ha x hx
  have hsum_even : Summable (fun n : ℕ => phi (x + (2 * n : ℕ) * a)) := by
    have := hsum.comp_injective (show Function.Injective (fun n : ℕ => 2 * n) from
      fun m n h => by dsimp at h; omega)
    simpa [Function.comp_def] using this
  have hsum_odd : Summable (fun n : ℕ => phi (x + (2 * n + 1 : ℕ) * a)) := by
    have := hsum.comp_injective (show Function.Injective (fun n : ℕ => 2 * n + 1) from
      fun m n h => by dsimp at h; omega)
    simpa [Function.comp_def] using this
  have hsum_even2 : Summable (fun n : ℕ => phi (x + (2 * n + 2 : ℕ) * a)) := by
    have := hsum.comp_injective (show Function.Injective (fun n : ℕ => 2 * n + 2) from
      fun m n h => by dsimp at h; omega)
    simpa [Function.comp_def] using this
  have h1 : altTail a x = (∑' n : ℕ, phi (x + (2 * n : ℕ) * a)) -
      (∑' n : ℕ, phi (x + (2 * n + 1 : ℕ) * a)) :=
    hsum_even.tsum_sub hsum_odd
  have h2 : altTail a (x + a) = (∑' n : ℕ, phi (x + (2 * n + 1 : ℕ) * a)) -
      (∑' n : ℕ, phi (x + (2 * n + 2 : ℕ) * a)) := by
    have heq1 : ∀ n : ℕ, phi (x + a + (2 * n : ℕ) * a) = phi (x + (2 * n + 1 : ℕ) * a) := by
      intro n; congr 1; push_cast; ring
    have heq2 : ∀ n : ℕ, phi (x + a + (2 * n + 1 : ℕ) * a) = phi (x + (2 * n + 2 : ℕ) * a) := by
      intro n; congr 1; push_cast; ring
    unfold altTail
    simp_rw [heq1, heq2]
    exact hsum_odd.tsum_sub hsum_even2
  have h3 : (∑' n : ℕ, phi (x + (2 * n : ℕ) * a)) =
      phi x + ∑' n : ℕ, phi (x + (2 * n + 2 : ℕ) * a) := by
    rw [hsum_even.tsum_eq_zero_add]
    have h0 : phi (x + (2 * 0 : ℕ) * a) = phi x := by simp
    have hs : (fun n : ℕ => phi (x + (2 * (n + 1) : ℕ) * a)) =
        fun n : ℕ => phi (x + (2 * n + 2 : ℕ) * a) := by
      ext n
      rw [show 2 * (n + 1) = 2 * n + 2 by omega]
    rw [h0, hs]
  linarith

lemma altTail_le_phi {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : altTail a x ≤ phi x := by
  have h1 := altTail_add_shift ha hx
  have h2 := altTail_nonneg ha (by linarith : 0 ≤ x + a)
  linarith

lemma altTail_measurable (a : ℝ) : Measurable (altTail a) := by
  unfold altTail
  refine Measurable.tsum fun n => ?_
  exact (phi_continuous.measurable.comp (measurable_id.add_const _)).sub
    (phi_continuous.measurable.comp (measurable_id.add_const _))

lemma conjunct7 :
    ∀ a b : ℝ, 0 ≤ a → a < b → 2 * a ≤ b →
      2 * centerMass a + 4 * rightTail (b / 2) ≤ 1 → SupportsCoupling (finiteStrip a b) := by
  intro a b ha hab h2ab hineq
  haveI : IsProbabilityMeasure standardNormal := standardNormal_prob
  haveI : NoAtoms standardNormal := standardNormal_noAtoms
  rcases ha.eq_or_lt with rfl | ha_pos
  · refine ⟨standardNormal.map (fun x => (x, x)), ?_, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst (by fun_prop)]
      exact Measure.map_id
    · rw [Measure.map_map measurable_snd (by fun_prop)]
      exact Measure.map_id
    · have hmeas : MeasurableSet (finiteStrip 0 b) :=
        (measurableSet_le measurable_const
          (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable).inter
        (measurableSet_le (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
          measurable_const)
      rw [Measure.map_apply (by fun_prop) hmeas]
      have hpre : (fun x : ℝ => (x, x)) ⁻¹' finiteStrip 0 b = Set.univ := by
        ext x; simp [finiteStrip, hab.le]
      rw [hpre, measure_univ]
  · let g : ℝ → ℝ := altTail a
    have hg_meas : Measurable g := altTail_measurable a
    let νR : Measure ℝ := (volume.restrict (Set.Ioi (b / 2))).withDensity (fun x => ENNReal.ofReal (g x))
    let πR1 : Measure (ℝ × ℝ) := νR.map (fun x => (x, x - a))
    let πR2 : Measure (ℝ × ℝ) := νR.map (fun x => (x - a, x))
    let πL1 : Measure (ℝ × ℝ) := νR.map (fun x => (-x, -(x - a)))
    let πL2 : Measure (ℝ × ℝ) := νR.map (fun x => (-(x - a), -x))
    let π_tail : Measure (ℝ × ℝ) := πR1 + πR2 + πL1 + πL2
    have hstrip_meas : MeasurableSet (finiteStrip a b) :=
      (measurableSet_le measurable_const
        (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable).inter
      (measurableSet_le (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
        measurable_const)
    have htail_supp : π_tail (finiteStrip a b)ᶜ = 0 := by
      have h1 : πR1 (finiteStrip a b)ᶜ = 0 := by
        rw [Measure.map_apply (by fun_prop) hstrip_meas.compl]
        have hempty : (fun x : ℝ => (x, x - a)) ⁻¹' (finiteStrip a b)ᶜ = ∅ := by
          ext x
          simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not,
            finiteStrip, mem_setOf_eq]
          rw [show x - (x - a) = a by ring, abs_of_pos ha_pos]
          exact ⟨le_rfl, hab.le⟩
        rw [hempty, measure_empty]
      have h2 : πR2 (finiteStrip a b)ᶜ = 0 := by
        rw [Measure.map_apply (by fun_prop) hstrip_meas.compl]
        have hempty : (fun x : ℝ => (x - a, x)) ⁻¹' (finiteStrip a b)ᶜ = ∅ := by
          ext x
          simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not,
            finiteStrip, mem_setOf_eq]
          rw [show x - a - x = -a by ring, abs_neg, abs_of_pos ha_pos]
          exact ⟨le_rfl, hab.le⟩
        rw [hempty, measure_empty]
      have h3 : πL1 (finiteStrip a b)ᶜ = 0 := by
        rw [Measure.map_apply (by fun_prop) hstrip_meas.compl]
        have hempty : (fun x : ℝ => (-x, -(x - a))) ⁻¹' (finiteStrip a b)ᶜ = ∅ := by
          ext x
          simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not,
            finiteStrip, mem_setOf_eq]
          rw [show -x - -(x - a) = -a by ring, abs_neg, abs_of_pos ha_pos]
          exact ⟨le_rfl, hab.le⟩
        rw [hempty, measure_empty]
      have h4 : πL2 (finiteStrip a b)ᶜ = 0 := by
        rw [Measure.map_apply (by fun_prop) hstrip_meas.compl]
        have hempty : (fun x : ℝ => (-(x - a), -x)) ⁻¹' (finiteStrip a b)ᶜ = ∅ := by
          ext x
          simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not,
            finiteStrip, mem_setOf_eq]
          rw [show -(x - a) - -x = a by ring, abs_of_pos ha_pos]
          exact ⟨le_rfl, hab.le⟩
        rw [hempty, measure_empty]
      simp [π_tail, h1, h2, h3, h4]
    let ψ : ℝ → ℝ := fun x =>
      (if b / 2 < x then g x else 0) +
      (if b / 2 - a < x then g (x + a) else 0) +
      (if x < -(b / 2) then g (-x) else 0) +
      (if x < -(b / 2 - a) then g (-x + a) else 0)
    have hψ_meas : Measurable ψ := by
      refine (((Measurable.ite measurableSet_Ioi hg_meas measurable_const).add
        (Measurable.ite measurableSet_Ioi (hg_meas.comp (measurable_id.add_const a)) measurable_const)).add
        (Measurable.ite measurableSet_Iio (hg_meas.comp measurable_neg) measurable_const)).add
        (Measurable.ite measurableSet_Iio (hg_meas.comp (measurable_neg.add_const a)) measurable_const)
    have hνR_eq : νR = volume.withDensity (fun x => ENNReal.ofReal (if b / 2 < x then g x else 0)) := by
      apply Measure.ext
      intro s hs
      rw [withDensity_apply _ hs, withDensity_apply _ hs,
        Measure.restrict_restrict hs,
        ← lintegral_indicator (hs.inter measurableSet_Ioi),
        ← lintegral_indicator hs]
      congr 1; ext x
      by_cases hx : x ∈ s <;> by_cases hb' : b / 2 < x <;>
        simp [hx, hb', Set.indicator, mem_inter_iff, mem_Ioi]
    have hνR_sub_eq : νR.map (fun x => x - a) =
        volume.withDensity (fun x => ENNReal.ofReal (if b / 2 - a < x then g (x + a) else 0)) := by
      rw [hνR_eq]
      apply Measure.ext
      intro s hs
      have hsubm : Measurable (fun x : ℝ => x - a) := by fun_prop
      rw [Measure.map_apply hsubm hs,
        withDensity_apply _ (hsubm hs),
        withDensity_apply _ hs,
        ← lintegral_indicator (hsubm hs),
        ← lintegral_indicator hs]
      have hvp : MeasurePreserving (fun x : ℝ => x + a) volume volume :=
        measurePreserving_add_right volume a
      rw [← hvp.lintegral_comp (by
        exact (ENNReal.measurable_ofReal.comp
          (Measurable.ite measurableSet_Ioi hg_meas measurable_const)).indicator (hsubm hs))]
      congr 1; ext x
      by_cases hx : x ∈ s <;> by_cases hb' : b / 2 - a < x
      · simp only [Set.indicator, mem_preimage, add_sub_cancel_right, hx, ↓reduceIte,
          hb', show b / 2 < x + a by linarith]
      · simp only [Set.indicator, mem_preimage, add_sub_cancel_right, hx, ↓reduceIte,
          hb', show ¬ b / 2 < x + a by linarith]
      · simp only [Set.indicator, mem_preimage, add_sub_cancel_right, hx, ↓reduceIte]
      · simp only [Set.indicator, mem_preimage, add_sub_cancel_right, hx, ↓reduceIte]
    have hνR_neg_eq : νR.map (fun x => -x) =
        volume.withDensity (fun x => ENNReal.ofReal (if x < -(b / 2) then g (-x) else 0)) := by
      rw [hνR_eq]
      apply Measure.ext
      intro s hs
      rw [Measure.map_apply measurable_neg hs,
        withDensity_apply _ (measurable_neg hs),
        withDensity_apply _ hs,
        ← lintegral_indicator (measurable_neg hs),
        ← lintegral_indicator hs]
      have hvp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
        Measure.measurePreserving_neg volume
      rw [← hvp.lintegral_comp (by
        exact (ENNReal.measurable_ofReal.comp
          (Measurable.ite measurableSet_Ioi hg_meas measurable_const)).indicator (measurable_neg hs))]
      congr 1; ext x
      by_cases hx : x ∈ s <;> by_cases hb' : x < -(b / 2)
      · simp [hx, hb', Set.indicator, lt_neg.mp hb']
      · simp [hx, hb', Set.indicator, show ¬ b / 2 < -x by linarith]
      · simp [hx, hb', Set.indicator]
      · simp [hx, hb', Set.indicator]
    have hνR_neg_sub_eq : νR.map (fun x => -(x - a)) =
        volume.withDensity (fun x => ENNReal.ofReal (if x < -(b / 2 - a) then g (-x + a) else 0)) := by
      have heq : (fun x : ℝ => -(x - a)) = (fun y => -y) ∘ (fun x => x - a) := rfl
      rw [heq, ← Measure.map_map measurable_neg (by fun_prop), hνR_sub_eq]
      apply Measure.ext
      intro s hs
      rw [Measure.map_apply measurable_neg hs,
        withDensity_apply _ (measurable_neg hs),
        withDensity_apply _ hs,
        ← lintegral_indicator (measurable_neg hs),
        ← lintegral_indicator hs]
      have hvp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
        Measure.measurePreserving_neg volume
      rw [← hvp.lintegral_comp (by
        exact (ENNReal.measurable_ofReal.comp
          (Measurable.ite measurableSet_Ioi (hg_meas.comp (measurable_id.add_const a))
            measurable_const)).indicator (measurable_neg hs))]
      congr 1; ext x
      by_cases hx : x ∈ s <;> by_cases hb' : x < -(b / 2 - a)
      · simp only [Set.indicator, mem_preimage, neg_neg, hx, ↓reduceIte,
          hb', show b / 2 - a < -x by linarith]
      · simp only [Set.indicator, mem_preimage, neg_neg, hx, ↓reduceIte,
          hb', show ¬ b / 2 - a < -x by linarith]
      · simp only [Set.indicator, mem_preimage, neg_neg, hx, ↓reduceIte]
      · simp only [Set.indicator, mem_preimage, neg_neg, hx, ↓reduceIte]
    have htail_fst : π_tail.map Prod.fst = volume.withDensity (fun x => ENNReal.ofReal (ψ x)) := by
      simp only [π_tail, Measure.map_add _ _ measurable_fst]
      have h1 : πR1.map Prod.fst = νR := by
        rw [Measure.map_map measurable_fst (by fun_prop)]
        exact Measure.map_id
      have h2 : πR2.map Prod.fst = νR.map (fun x => x - a) := by
        rw [Measure.map_map measurable_fst (by fun_prop)]
        rfl
      have h3 : πL1.map Prod.fst = νR.map (fun x => -x) := by
        rw [Measure.map_map measurable_fst (by fun_prop)]
        rfl
      have h4 : πL2.map Prod.fst = νR.map (fun x => -(x - a)) := by
        rw [Measure.map_map measurable_fst (by fun_prop)]
        rfl
      rw [h1, h2, h3, h4, hνR_sub_eq, hνR_neg_eq, hνR_neg_sub_eq, hνR_eq]
      have hm1 : Measurable (fun x : ℝ => ENNReal.ofReal (if b / 2 < x then g x else 0)) :=
        ENNReal.measurable_ofReal.comp (Measurable.ite measurableSet_Ioi hg_meas measurable_const)
      have hm2 : Measurable (fun x : ℝ => ENNReal.ofReal (if b / 2 - a < x then g (x + a) else 0)) :=
        ENNReal.measurable_ofReal.comp
          (Measurable.ite measurableSet_Ioi (hg_meas.comp (measurable_id.add_const a)) measurable_const)
      have hm3 : Measurable (fun x : ℝ => ENNReal.ofReal (if x < -(b / 2) then g (-x) else 0)) :=
        ENNReal.measurable_ofReal.comp (Measurable.ite measurableSet_Iio (hg_meas.comp measurable_neg) measurable_const)
      rw [← withDensity_add_left hm1, ← withDensity_add_left (hm1.add hm2),
        ← withDensity_add_left ((hm1.add hm2).add hm3)]
      congr 1; ext x
      have ha1 : 0 ≤ if b / 2 < x then g x else 0 := by
        split_ifs with h
        · exact altTail_nonneg ha_pos (by linarith)
        · exact le_rfl
      have ha2 : 0 ≤ if b / 2 - a < x then g (x + a) else 0 := by
        split_ifs with h
        · exact altTail_nonneg ha_pos (by linarith)
        · exact le_rfl
      have ha3 : 0 ≤ if x < -(b / 2) then g (-x) else 0 := by
        split_ifs with h
        · exact altTail_nonneg ha_pos (by linarith)
        · exact le_rfl
      have ha4 : 0 ≤ if x < -(b / 2 - a) then g (-x + a) else 0 := by
        split_ifs with h
        · exact altTail_nonneg ha_pos (by linarith)
        · exact le_rfl
      simp only [Pi.add_apply, ψ, ← ENNReal.ofReal_add ha1 ha2,
        ← ENNReal.ofReal_add (add_nonneg ha1 ha2) ha3,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg ha1 ha2) ha3) ha4]
    have htail_snd : π_tail.map Prod.snd = π_tail.map Prod.fst := by
      simp only [π_tail, Measure.map_add _ _ measurable_snd, Measure.map_add _ _ measurable_fst]
      have hf1 : πR1.map Prod.fst = νR := by
        rw [Measure.map_map measurable_fst (by fun_prop)]; exact Measure.map_id
      have hf2 : πR2.map Prod.fst = νR.map (fun x => x - a) := by
        rw [Measure.map_map measurable_fst (by fun_prop)]; rfl
      have hf3 : πL1.map Prod.fst = νR.map (fun x => -x) := by
        rw [Measure.map_map measurable_fst (by fun_prop)]; rfl
      have hf4 : πL2.map Prod.fst = νR.map (fun x => -(x - a)) := by
        rw [Measure.map_map measurable_fst (by fun_prop)]; rfl
      have hs1 : πR1.map Prod.snd = νR.map (fun x => x - a) := by
        rw [Measure.map_map measurable_snd (by fun_prop)]; rfl
      have hs2 : πR2.map Prod.snd = νR := by
        rw [Measure.map_map measurable_snd (by fun_prop)]; exact Measure.map_id
      have hs3 : πL1.map Prod.snd = νR.map (fun x => -(x - a)) := by
        rw [Measure.map_map measurable_snd (by fun_prop)]; rfl
      have hs4 : πL2.map Prod.snd = νR.map (fun x => -x) := by
        rw [Measure.map_map measurable_snd (by fun_prop)]; rfl
      rw [hf1, hf2, hf3, hf4, hs1, hs2, hs3, hs4]
      abel
    have hψ_le_phi : ∀ x : ℝ, ψ x ≤ phi x := by
      intro x
      dsimp only [ψ]
      by_cases hx1 : b / 2 < x
      · have hx2 : b / 2 - a < x := by linarith
        have hx3 : ¬ x < -(b / 2) := by linarith
        have hx4 : ¬ x < -(b / 2 - a) := by linarith
        simp only [hx1, hx2, hx3, hx4, ↓reduceIte, add_zero]
        exact (altTail_add_shift ha_pos (by linarith)).le
      · by_cases hx2 : b / 2 - a < x
        · have hx3 : ¬ x < -(b / 2) := by linarith
          have hx4 : ¬ x < -(b / 2 - a) := by linarith
          simp only [hx1, hx2, hx3, hx4, ↓reduceIte, zero_add, add_zero]
          calc g (x + a) ≤ phi (x + a) := altTail_le_phi ha_pos (by linarith)
            _ ≤ phi x := phi_le_of_abs_le (by
                rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith)
        · by_cases hx3 : x < -(b / 2)
          · have hx4 : x < -(b / 2 - a) := by linarith
            simp only [hx1, hx2, hx3, hx4, ↓reduceIte, zero_add]
            rw [← phi_neg x]
            exact (altTail_add_shift ha_pos (by linarith)).le
          · by_cases hx4 : x < -(b / 2 - a)
            · simp only [hx1, hx2, hx3, hx4, ↓reduceIte, zero_add]
              calc g (-x + a) ≤ phi (-x + a) := altTail_le_phi ha_pos (by linarith)
                _ ≤ phi (-x) := phi_le_of_abs_le (by
                    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith)
                _ = phi x := phi_neg x
            · simp only [hx1, hx2, hx3, hx4, ↓reduceIte, add_zero]
              exact phi_nonneg x
    have hψ_eq_out : ∀ x : ℝ, x ∉ Set.Icc (-b / 2) (b / 2) → ψ x = phi x := by
      intro x hx
      simp only [mem_Icc, not_and_or, not_le] at hx
      dsimp only [ψ]
      rcases hx with hxlo | hxhi
      · have hx1 : ¬ b / 2 < x := by linarith
        have hx2 : ¬ b / 2 - a < x := by linarith
        have hx3 : x < -(b / 2) := by linarith
        have hx4 : x < -(b / 2 - a) := by linarith
        simp only [hx1, hx2, hx3, hx4, ↓reduceIte, zero_add]
        rw [← phi_neg x]
        exact altTail_add_shift ha_pos (by linarith)
      · have hx1 : b / 2 < x := by linarith
        have hx2 : b / 2 - a < x := by linarith
        have hx3 : ¬ x < -(b / 2) := by linarith
        have hx4 : ¬ x < -(b / 2 - a) := by linarith
        simp only [hx1, hx2, hx3, hx4, ↓reduceIte, add_zero]
        exact altTail_add_shift ha_pos (by linarith)
    let ρ : ℝ → ℝ := fun x => phi x - ψ x
    have hρ_meas : Measurable ρ := phi_continuous.measurable.sub hψ_meas
    have hρ_nn : ∀ x, 0 ≤ ρ x := fun x => sub_nonneg.mpr (hψ_le_phi x)
    let μ_rem : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (ρ x))
    have hμ_add : μ_rem + π_tail.map Prod.fst = standardNormal := by
      dsimp only [μ_rem]
      have hmρ : Measurable (fun x : ℝ => ENNReal.ofReal (ρ x)) := ENNReal.measurable_ofReal.comp hρ_meas
      rw [htail_fst, standardNormal_eq_withDensity, ← withDensity_add_left hmρ]
      congr 1; ext x
      have hψ_nn : 0 ≤ ψ x := by
        dsimp only [ψ]
        apply add_nonneg (add_nonneg (add_nonneg _ _) _) _
        · split_ifs with h; exact altTail_nonneg ha_pos (by linarith); exact le_rfl
        · split_ifs with h; exact altTail_nonneg ha_pos (by linarith); exact le_rfl
        · split_ifs with h; exact altTail_nonneg ha_pos (by linarith); exact le_rfl
        · split_ifs with h; exact altTail_nonneg ha_pos (by linarith); exact le_rfl
      rw [Pi.add_apply, ← ENNReal.ofReal_add (hρ_nn x) hψ_nn, show ρ x + ψ x = phi x by dsimp [ρ]; ring]
      rfl
    have hμ_le : μ_rem ≤ standardNormal := by
      rw [← hμ_add]; exact Measure.le_add_right le_rfl
    haveI : IsFiniteMeasure μ_rem := isFiniteMeasure_of_le standardNormal hμ_le
    haveI : NullSingletonClass μ_rem :=
      ⟨fun x => le_antisymm ((hμ_le {x}).trans_eq (measure_singleton x)) bot_le⟩
    have hμ_supp : μ_rem (Set.Ioo (-b / 2) (b / 2))ᶜ = 0 := by
      rw [withDensity_apply _ measurableSet_Ioo.compl]
      have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioo (-b / 2) (b / 2))ᶜ), ENNReal.ofReal (ρ x) = 0 := by
        have hnull : volume ({-b / 2, b / 2} : Set ℝ) = 0 :=
          Set.Finite.measure_zero (by simp) volume
        have hdiff : ((Set.Ioo (-b / 2) (b / 2))ᶜ \ ({-b / 2, b / 2} : Set ℝ)) = (Set.Icc (-b / 2) (b / 2))ᶜ := by
          ext x
          simp only [mem_diff, mem_compl_iff, mem_Ioo, mem_insert_iff, mem_singleton_iff, mem_Icc,
            not_and_or, not_lt, not_le, not_or]
          constructor
          · rintro ⟨h1 | h1, h2, h3⟩
            · left; exact lt_of_le_of_ne h1 h2
            · right; exact lt_of_le_of_ne h1 (Ne.symm h3)
          · rintro (h | h)
            · exact ⟨Or.inl h.le, ne_of_lt h, by linarith⟩
            · exact ⟨Or.inr h.le, by linarith, ne_of_gt h⟩
        rw [ae_restrict_iff' measurableSet_Ioo.compl]
        filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx hmem
        have hnotIcc : x ∈ (Set.Icc (-b / 2) (b / 2))ᶜ := by
          rw [← hdiff]; exact ⟨hmem, hx⟩
        simp [ρ, hψ_eq_out x hnotIcc]
      exact (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hρ_meas)).mpr hae
    have hνR_le : νR Set.univ ≤ standardNormal (Set.Ioi (b / 2)) := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        standardNormal_eq_withDensity, withDensity_apply _ measurableSet_Ioi]
      apply setLIntegral_mono' measurableSet_Ioi
      intro x hx
      have := altTail_le_phi ha_pos (x := x) (by linarith [hx.out])
      exact ENNReal.ofReal_le_ofReal this
    have htail_mass : (π_tail.map Prod.fst).real Set.univ ≤ 4 * rightTail (b / 2) := by
      have h1 : (π_tail.map Prod.fst) Set.univ = 4 * νR Set.univ := by
        simp only [π_tail, Measure.map_add _ _ measurable_fst, Measure.coe_add, Pi.add_apply]
        have hf1 : (πR1.map Prod.fst) Set.univ = νR Set.univ := by
          rw [Measure.map_map measurable_fst (by fun_prop)]
          exact congrArg (fun m : Measure ℝ => m Set.univ) Measure.map_id
        have hf2 : (πR2.map Prod.fst) Set.univ = νR Set.univ := by
          rw [Measure.map_map measurable_fst (by fun_prop),
            Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ]
        have hf3 : (πL1.map Prod.fst) Set.univ = νR Set.univ := by
          rw [Measure.map_map measurable_fst (by fun_prop),
            Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ]
        have hf4 : (πL2.map Prod.fst) Set.univ = νR Set.univ := by
          rw [Measure.map_map measurable_fst (by fun_prop),
            Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ]
        rw [hf1, hf2, hf3, hf4]
        ring
      rw [Measure.real, h1, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
      have hle' : (νR Set.univ).toReal ≤ rightTail (b / 2) :=
        ENNReal.toReal_mono (measure_ne_top standardNormal _) hνR_le
      linarith
    have hμ_mass : 2 * centerMass a ≤ μ_rem.real Set.univ := by
      have hsum : μ_rem.real Set.univ + (π_tail.map Prod.fst).real Set.univ = 1 := by
        have hfin : (π_tail.map Prod.fst) Set.univ ≠ ∞ := by
          have : (π_tail.map Prod.fst) Set.univ ≤ standardNormal Set.univ := by
            rw [← hμ_add]; exact le_add_self
          exact ne_top_of_le_ne_top (measure_ne_top _ _) this
        have hadd := congrArg (fun m : Measure ℝ => m.real Set.univ) hμ_add
        rw [Measure.real, Measure.coe_add, Pi.add_apply,
          ENNReal.toReal_add (measure_ne_top μ_rem _) hfin, probReal_univ] at hadd
        exact hadd
      linarith
    have hM_pos : 0 < μ_rem.real Set.univ := by
      have hcm_pos : 0 < centerMass a := standardNormal_Ioo_pos (by linarith)
      linarith
    obtain ⟨π_mid, hmid_fst, hmid_snd, -, hmid_strip⟩ := quantile_coupling (μ := μ_rem)
      ha_pos.le hM_pos
      (fun x y hxy hw => by
        have hle : μ_rem.real (Set.Ioo x y) ≤ standardNormal.real (Set.Ioo x y) :=
          ENNReal.toReal_mono (measure_ne_top _ _) (hμ_le (Set.Ioo x y))
        have hlt := standardNormal_Ioo_lt_centerMass hxy hw
        linarith)
    have hmid_null : π_mid (finiteStrip a b)ᶜ = 0 := hmid_strip b (by linarith) hμ_supp
    refine ⟨π_mid + π_tail, ?_, ?_, ?_⟩
    · rw [Measure.map_add _ _ measurable_fst, hmid_fst, hμ_add]
    · rw [Measure.map_add _ _ measurable_snd, hmid_snd, htail_snd, hμ_add]
    · haveI : IsProbabilityMeasure (π_mid + π_tail) :=
        isProbabilityMeasure_of_coupling (by rw [Measure.map_add _ _ measurable_fst, hmid_fst, hμ_add])
      have hcompl : (π_mid + π_tail) (finiteStrip a b)ᶜ = 0 := by
        simp [hmid_null, htail_supp]
      have hsum := measure_add_measure_compl (μ := π_mid + π_tail) hstrip_meas
      rw [hcompl, add_zero, measure_univ] at hsum
      exact hsum

lemma conjunct5 :
    ∀ a : ℝ, 0 ≤ a →
      ((∃ b : ℝ, a < b ∧ SupportsCoupling (finiteStrip a b)) ↔ centerMass a < 1 / 2) := by
  intro a ha
  constructor
  · rintro ⟨b, hab, hsupp⟩
    have h1 := conjunct6 a b ha hab hsupp
    have h2 := rightTail_pos (b + a / 2)
    linarith
  · intro hcm
    have hε : 0 < (1 - 2 * centerMass a) / 4 := by linarith
    obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp rightTail_tendsto_zero) ((1 - 2 * centerMass a) / 4) hε
    let b : ℝ := max (2 * R + 2) (max (2 * a + 1) 1)
    have hab : a < b := by
      have : 2 * a + 1 ≤ b := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    have h2ab : 2 * a ≤ b := by
      have : 2 * a + 1 ≤ b := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    have hbR : R ≤ b / 2 := by
      have : 2 * R + 2 ≤ b := le_max_left _ _
      linarith
    have htail := hR (b / 2) hbR
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (rightTail_nonneg (b / 2))] at htail
    exact ⟨b, hab, conjunct7 a b ha hab h2ab (by linarith)⟩

end OMA.P_mo_56968

theorem OMA.solution : type_of% @OMA.S_mo_56968.main :=
  ⟨OMA.P_mo_56968.conjunct1,
   OMA.P_mo_56968.conjunct2,
   OMA.P_mo_56968.conjunct3,
   OMA.P_mo_56968.conjunct4,
   OMA.P_mo_56968.conjunct5,
   OMA.P_mo_56968.conjunct6,
   OMA.P_mo_56968.conjunct7⟩
