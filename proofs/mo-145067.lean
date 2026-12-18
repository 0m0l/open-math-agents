import OMAStatements.S_mo_145067

open OMA.S_mo_145067
open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace OMA.P_mo_145067

abbrev X := EuclideanSpace ℝ (Fin 1)

noncomputable abbrev u0 : X → ℝ := (closedBall (0 : X) 1).indicator (fun _ => (1 : ℝ))

noncomputable def e0 : X := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

lemma norm_e0 : ‖e0‖ = 1 := by simp [e0]

noncomputable def V : ℝ := (volume (ball (0 : X) 1)).toReal

lemma V_pos : 0 < V := by
  unfold V
  exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

lemma vol_ball (x : X) {r : ℝ} (hr : 0 < r) : volume (ball x r) = ENNReal.ofReal (r * V) := by
  rw [Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin, pow_one, V,
    ENNReal.ofReal_mul hr.le, ENNReal.ofReal_toReal measure_ball_lt_top.ne]

lemma supp : essentialSupport u0 = closedBall (0 : X) 1 := by
  have h1 : {x | u0 x ≠ 0} = closedBall (0 : X) 1 := by
    ext x; simp [u0, Set.indicator_apply]
  unfold essentialSupport
  rw [h1]
  ext x
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro h
    by_contra hx
    have hU : (closedBall (0 : X) 1)ᶜ ∈ 𝓝 x := isClosed_closedBall.isOpen_compl.mem_nhds hx
    have := h _ hU
    rw [Measure.restrict_apply' measurableSet_closedBall] at this
    simp at this
  · intro hx U hU
    rw [Measure.restrict_apply' measurableSet_closedBall]
    have hcl : x ∈ closure (ball (0 : X) 1) := by rw [closure_ball _ one_ne_zero]; exact hx
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.mp hcl _ (interior_mem_nhds.mpr hU)
    have hpos : 0 < volume (interior U ∩ ball (0 : X) 1) :=
      (isOpen_interior.inter isOpen_ball).measure_pos volume ⟨y, hy1, hy2⟩
    exact lt_of_lt_of_le hpos
      (measure_mono (Set.inter_subset_inter interior_subset ball_subset_closedBall))

noncomputable def c0 : ℝ := V * Real.exp (-4) / Real.sqrt (4 * Real.pi)

lemma c0_pos : 0 < c0 := by unfold c0; have := V_pos; positivity

lemma kernel_cont (t : Set.Ioi (0 : ℝ)) : Continuous (heatKernel (d := 1) t) := by
  unfold heatKernel; fun_prop

lemma kernel_nonneg (t : Set.Ioi (0 : ℝ)) (y : X) : 0 ≤ heatKernel t y := by
  unfold heatKernel
  have ht : 0 < (t : ℝ) := t.2
  have : 0 ≤ Real.rpow (4 * Real.pi * (t : ℝ)) (((1 : ℕ) : ℝ) / 2) :=
    Real.rpow_nonneg (by positivity) _
  exact mul_nonneg (inv_nonneg.mpr this) (Real.exp_pos _).le

lemma rpow_eq (s : ℝ) (hs : 0 < s) :
    Real.rpow (4 * Real.pi * s ^ 2) (((1 : ℕ) : ℝ) / 2) = Real.sqrt (4 * Real.pi) * s := by
  rw [Nat.cast_one]
  show (4 * Real.pi * s ^ 2) ^ ((1 : ℝ) / 2) = _
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]

lemma kernel_lb (s : ℝ) (hs : 0 < s) (t : Set.Ioi (0 : ℝ)) (ht : (t : ℝ) = s ^ 2) (y : X)
    (hy : ‖y‖ ≤ 4 * s) :
    (Real.sqrt (4 * Real.pi) * s)⁻¹ * Real.exp (-4) ≤ heatKernel t y := by
  unfold heatKernel
  rw [ht, rpow_eq s hs]
  have h1 : ‖y‖ ^ 2 / (4 * s ^ 2) ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg y]
  have h2 : Real.exp (-4) ≤ Real.exp (-(‖y‖ ^ 2) / (4 * s ^ 2)) := by
    apply Real.exp_le_exp.mpr; rw [neg_div]; linarith
  have h3 : 0 < Real.sqrt (4 * Real.pi) * s := by positivity
  exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr h3.le)

lemma pointwise (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1 / 4) (t : Set.Ioi (0 : ℝ))
    (ht : (t : ℝ) = s ^ 2) (x : X) (hx : x ∈ ball ((1 + s) • e0) (s / 2)) :
    c0 ≤ heatEvolution u0 t x := by
  set z : X := (1 - s) • e0 with hz
  have hzn : ‖z‖ = 1 - s := by
    rw [hz, norm_smul, norm_e0, mul_one, Real.norm_of_nonneg (by linarith)]
  have hxz : ‖x - z‖ < 5 / 2 * s := by
    have h1 : ‖x - (1 + s) • e0‖ < s / 2 := by rw [← dist_eq_norm]; exact hx
    have h2 : (1 + s) • e0 - z = (2 * s) • e0 := by rw [hz, ← sub_smul]; congr 1; ring
    have h3 : ‖(2 * s) • e0‖ = 2 * s := by
      rw [norm_smul, norm_e0, mul_one, Real.norm_of_nonneg (by linarith)]
    calc ‖x - z‖ = ‖(x - (1 + s) • e0) + ((1 + s) • e0 - z)‖ := by congr 1; abel
      _ ≤ ‖x - (1 + s) • e0‖ + ‖(1 + s) • e0 - z‖ := norm_add_le _ _
      _ < 5 / 2 * s := by rw [h2, h3]; linarith
  have hint : IntegrableOn (heatKernel t) (closedBall x 1) volume :=
    (kernel_cont t).continuousOn.integrableOn_compact (isCompact_closedBall x 1)
  have hconv : heatEvolution u0 t x = ∫ y in closedBall x 1, heatKernel t y := by
    unfold heatEvolution
    rw [convolution_def, ← integral_indicator measurableSet_closedBall]
    congr 1
    ext y
    rw [ContinuousLinearMap.mul_apply']
    show heatKernel t y * (closedBall (0 : X) 1).indicator (fun _ => (1 : ℝ)) (x - y) = _
    by_cases hy : ‖y - x‖ ≤ 1
    · have hy' : x - y ∈ closedBall (0 : X) 1 := by
        rw [mem_closedBall, dist_zero_right, norm_sub_rev]; exact hy
      have hy'' : y ∈ closedBall x 1 := by rw [mem_closedBall, dist_eq_norm]; exact hy
      rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy'', mul_one]
    · have hy' : x - y ∉ closedBall (0 : X) 1 := by
        rw [mem_closedBall, dist_zero_right, norm_sub_rev]; exact hy
      have hy'' : y ∉ closedBall x 1 := by rw [mem_closedBall, dist_eq_norm]; exact hy
      rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy'', mul_zero]
  have hsub : ball (x - z) s ⊆ closedBall x 1 := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    rw [mem_closedBall, dist_eq_norm]
    calc ‖y - x‖ = ‖(y - (x - z)) - z‖ := by congr 1; abel
      _ ≤ ‖y - (x - z)‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 1 := by rw [hzn]; linarith
  have hmono : ∫ y in ball (x - z) s, heatKernel t y ≤ ∫ y in closedBall x 1, heatKernel t y :=
    setIntegral_mono_set hint (ae_of_all _ (fun y => kernel_nonneg t y)) hsub.eventuallyLE
  have hlb : (Real.sqrt (4 * Real.pi) * s)⁻¹ * Real.exp (-4) * volume.real (ball (x - z) s)
      ≤ ∫ y in ball (x - z) s, heatKernel t y := by
    apply setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_lt_top.ne
    · intro y hy
      apply kernel_lb s hs t ht y
      rw [mem_ball, dist_eq_norm] at hy
      calc ‖y‖ = ‖(y - (x - z)) + (x - z)‖ := by congr 1; abel
        _ ≤ ‖y - (x - z)‖ + ‖x - z‖ := norm_add_le _ _
        _ ≤ 4 * s := by linarith
    · exact hint.mono_set hsub
  have hreal : volume.real (ball (x - z) s) = s * V := by
    rw [Measure.real, vol_ball _ hs, ENNReal.toReal_ofReal (by have := V_pos; positivity)]
  rw [hconv]
  refine le_trans (le_of_eq ?_) (hlb.trans hmono)
  rw [hreal, c0]
  have : 0 < Real.sqrt (4 * Real.pi) := by positivity
  field_simp

lemma ratio_lb (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1 / 4) (hsV : s * V ≤ 1) (t : Set.Ioi (0 : ℝ))
    (ht : (t : ℝ) = s ^ 2) :
    ENNReal.ofReal (c0 * V / 2) ≤
      eLpNorm (heatEvolution u0 t) (ENNReal.ofReal 2) (volume.restrict (closedBall (0 : X) 1)ᶜ) /
        ENNReal.ofReal (t : ℝ) := by
  set A : Set X := ball ((1 + s) • e0) (s / 2) with hA
  have hc0 := c0_pos
  have hV := V_pos
  have hAsub : A ⊆ (closedBall (0 : X) 1)ᶜ := by
    intro x hx
    rw [hA, mem_ball, dist_eq_norm] at hx
    simp only [Set.mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    have h1 : ‖(1 + s) • e0‖ = 1 + s := by
      rw [norm_smul, norm_e0, mul_one, Real.norm_of_nonneg (by linarith)]
    have h2 := norm_sub_norm_le ((1 + s) • e0) x
    rw [norm_sub_rev] at h2
    linarith
  have hvolA : volume A = ENNReal.ofReal (s / 2 * V) := vol_ball _ (by linarith)
  have h1 : eLpNorm (fun _ : X => c0) (ENNReal.ofReal 2) (volume.restrict A) ≤
      eLpNorm (heatEvolution u0 t) (ENNReal.ofReal 2) (volume.restrict (closedBall (0 : X) 1)ᶜ) := by
    refine le_trans ?_ (eLpNorm_mono_measure _ (Measure.restrict_mono hAsub le_rfl))
    apply eLpNorm_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_of_nonneg hc0.le, Real.norm_eq_abs]
    exact (pointwise s hs hs1 t ht x hx).trans (le_abs_self _)
  rw [eLpNorm_const' _ (by simp) (by simp), Measure.restrict_apply_univ, hvolA,
    ENNReal.toReal_ofReal (by norm_num)] at h1
  have hm1 : ENNReal.ofReal (s / 2 * V) ≤ 1 := by
    rw [ENNReal.ofReal_le_one]; nlinarith
  have hm2 : ENNReal.ofReal (s / 2 * V) ≤ ENNReal.ofReal (s / 2 * V) ^ (1 / (2 : ℝ)) := by
    have := ENNReal.rpow_le_rpow_of_exponent_ge hm1 (show (1 / (2 : ℝ)) ≤ 1 by norm_num)
    simpa using this
  have hss : s ^ 2 ≤ s := by nlinarith
  have hk : 0 < c0 * V := mul_pos hc0 hV
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by rw [ht]; simp; positivity))
    (Or.inl ENNReal.ofReal_ne_top), ht]
  calc ENNReal.ofReal (c0 * V / 2) * ENNReal.ofReal (s ^ 2)
      = ENNReal.ofReal (c0 * V / 2 * s ^ 2) := (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (c0 * (s / 2 * V)) :=
        ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left hss hk.le])
    _ = ‖c0‖ₑ * ENNReal.ofReal (s / 2 * V) := by
        rw [ENNReal.ofReal_mul hc0.le, Real.enorm_eq_ofReal hc0.le]
    _ ≤ ‖c0‖ₑ * ENNReal.ofReal (s / 2 * V) ^ (1 / (2 : ℝ)) := by gcongr
    _ ≤ _ := h1

end OMA.P_mo_145067

open OMA.P_mo_145067 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_145067.main) := by
  intro h
  have hT := h 1 one_pos (closedBall (0 : X) 1) isClosed_closedBall
    (measure_closedBall_pos volume _ one_pos) measure_closedBall_lt_top u0
    (ae_of_all _ (fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)) 2 (by norm_num)
    (memLp_indicator_const _ measurableSet_closedBall _ (Or.inr measure_closedBall_lt_top.ne))
    (memLp_indicator_const _ measurableSet_closedBall _ (Or.inr measure_closedBall_lt_top.ne))
    supp
  have hV := V_pos
  have hc0 := c0_pos
  have hδpos : 0 < ENNReal.ofReal (c0 * V / 2) := by
    rw [ENNReal.ofReal_pos]; positivity
  have hev := hT.eventually (gt_mem_nhds hδpos)
  rw [Filter.eventually_comap] at hev
  have hεpos : 0 < min (1 / 16 : ℝ) ((1 / (V + 1)) ^ 2) := by positivity
  obtain ⟨b, hb1, hb2⟩ := (hev.and (Ioo_mem_nhdsGT hεpos)).exists
  have hb0 : 0 < b := hb2.1
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have hsq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb0.le
  have hs1 : Real.sqrt b ≤ 1 / 4 := by
    have : b < 1 / 16 := lt_of_lt_of_le hb2.2 (min_le_left _ _)
    nlinarith
  have hsV : Real.sqrt b * V ≤ 1 := by
    have hb3 : b < (1 / (V + 1)) ^ 2 := lt_of_lt_of_le hb2.2 (min_le_right _ _)
    have hq : 0 < 1 / (V + 1) := by positivity
    have hlt : Real.sqrt b < 1 / (V + 1) := by nlinarith
    rw [lt_div_iff₀ (by positivity)] at hlt
    nlinarith
  have hA := ratio_lb (Real.sqrt b) hs hs1 hsV ⟨b, hb0⟩ hsq.symm
  have hB := hb1 ⟨b, hb0⟩ rfl
  exact lt_irrefl _ (lt_of_le_of_lt hA hB)
