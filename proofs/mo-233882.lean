import OMAStatements.S_mo_233882
import Mathlib

-- Problem: Distance to the level sets of an almost linear function
-- Statement: statements/mo-233882.lean (declaration OMA.S_mo_233882.main)

open MeasureTheory Metric Set Filter
open scoped BigOperators ContDiff ENNReal

namespace Mo233882Counterexample

noncomputable section

private abbrev Space5 := EuclideanSpace ℝ (Fin 5)

private def bumpHessSq (u : Space5 → ℝ) (x : Space5) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5,
    (iteratedFDeriv ℝ 2 u x (fun k => EuclideanSpace.single (if k = 0 then i else j) 1)) ^ 2

private def counterexampleBadPairs (u : Space5 → ℝ) (R ε : ℝ) : Set (Space5 × Space5) :=
  {p | p.1 ∈ ball 0 1 ∧ p.2 ∈ ball 0 1 ∧
    ε < abs (abs (u p.2 - u p.1) - infDist p.2 {z ∈ ball 0 R | u z = u p.1})}

private def direction : Space5 := EuclideanSpace.single (0 : Fin 5) 1
private def coordinate : Space5 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 5)

private theorem direction_norm : ‖direction‖ = 1 := by simp [direction]
private theorem coordinate_direction : coordinate direction = 1 := by simp [coordinate, direction]

private theorem coordinate_norm : ‖coordinate‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    simpa [coordinate] using PiLp.norm_apply_le x (0 : Fin 5)
  · simpa [coordinate_direction, direction_norm] using coordinate.le_opNorm direction

private theorem coordinate_diff_le (x y : Space5) : |coordinate x - coordinate y| ≤ dist x y := by
  rw [← coordinate.map_sub, ← Real.norm_eq_abs, dist_eq_norm]
  simpa [coordinate_norm] using coordinate.le_opNorm (x - y)

private def unitBump : ContDiffBump (0 : Space5) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def scaled (r : ℝ) (x : Space5) : ℝ := unitBump (r⁻¹ • x)
private def perturbed (r : ℝ) (x : Space5) : ℝ := coordinate x + scaled r x

private theorem scaled_smooth (r : ℝ) : ContDiff ℝ ∞ (scaled r) :=
  unitBump.contDiff.comp (contDiff_const_smul r⁻¹)

private theorem perturbed_smooth (r : ℝ) : ContDiff ℝ ∞ (perturbed r) :=
  coordinate.contDiff.add (scaled_smooth r)

private theorem scaled_zero {r : ℝ} (hr : 0 < r) {x : Space5} (hx : r ≤ ‖x‖) : scaled r x = 0 := by
  apply unitBump.zero_of_le_dist
  change 1 ≤ dist (r⁻¹ • x) 0
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [← div_eq_inv_mul]
  exact (one_le_div hr).mpr hx

private theorem scaled_support {r : ℝ} (hr : 0 < r) : tsupport (scaled r) ⊆ closedBall 0 r := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra h
  apply hx
  have hn : r < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using h
  exact scaled_zero hr hn.le

private theorem scaled_iterated_zero {r : ℝ} (hr : 0 < r) (k : ℕ) {x : Space5}
    (hx : x ∉ closedBall 0 r) : iteratedFDeriv ℝ k (scaled r) x = 0 := by
  by_contra h
  exact hx (scaled_support hr (support_iteratedFDeriv_subset (𝕜 := ℝ) k h))

private theorem perturbed_fderiv (r : ℝ) (x : Space5) :
    fderiv ℝ (perturbed r) x = coordinate + fderiv ℝ (scaled r) x :=
  (coordinate.hasFDerivAt.add ((scaled_smooth r).differentiable (by simp) x).hasFDerivAt).fderiv

private theorem perturbed_second (r : ℝ) (x : Space5) :
    iteratedFDeriv ℝ 2 (perturbed r) x = iteratedFDeriv ℝ 2 (scaled r) x := by
  have hconst : fderiv ℝ (coordinate : Space5 → ℝ) = fun _ => coordinate := by
    funext y
    exact coordinate.fderiv
  have hL : iteratedFDeriv ℝ 2 (coordinate : Space5 → ℝ) x = 0 := by
    ext m
    simp [iteratedFDeriv_two_apply, hconst]
  have hs : ContDiff ℝ 2 (scaled r) := unitBump.contDiff.comp (contDiff_const_smul r⁻¹)
  change iteratedFDeriv ℝ 2 ((coordinate : Space5 → ℝ) + scaled r) x = _
  rw [iteratedFDeriv_add_apply coordinate.contDiff.contDiffAt hs.contDiffAt, hL, zero_add]

private theorem bump_derivatives_bounded : ∃ M : ℝ, 0 ≤ M ∧
    (∀ x, ‖iteratedFDeriv ℝ 1 (unitBump : Space5 → ℝ) x‖ ≤ M) ∧
    (∀ x, ‖iteratedFDeriv ℝ 2 (unitBump : Space5 → ℝ) x‖ ≤ M) := by
  obtain ⟨M1, hM1⟩ := (unitBump.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) 1).exists_bound_of_continuous
    (unitBump.contDiff : ContDiff ℝ 1 (unitBump : Space5 → ℝ)).continuous_iteratedFDeriv'
  obtain ⟨M2, hM2⟩ := (unitBump.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) 2).exists_bound_of_continuous
    (unitBump.contDiff : ContDiff ℝ 2 (unitBump : Space5 → ℝ)).continuous_iteratedFDeriv'
  exact ⟨max M1 M2, (norm_nonneg _).trans ((hM1 0).trans (le_max_left _ _)),
    fun x => (hM1 x).trans (le_max_left _ _), fun x => (hM2 x).trans (le_max_right _ _)⟩

private theorem scaled_bound {r M : ℝ} (hr : 0 < r) (k : ℕ)
    (hM : ∀ x, ‖iteratedFDeriv ℝ k (unitBump : Space5 → ℝ) x‖ ≤ M) (x : Space5) :
    ‖iteratedFDeriv ℝ k (scaled r) x‖ ≤ r⁻¹ ^ k * M := by
  rw [show iteratedFDeriv ℝ k (scaled r) x =
    r⁻¹ ^ k • iteratedFDeriv ℝ k (unitBump : Space5 → ℝ) (r⁻¹ • x) from
    congrFun (iteratedFDeriv_comp_const_smul r⁻¹ unitBump.contDiff) x,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hM _) (by positivity)

private theorem volume_scaled_ball {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure Space5).real (closedBall 0 r) =
      r ^ 5 * (volume : Measure Space5).real (closedBall 0 1) := by
  unfold Measure.real
  rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]

private theorem integral_le_scaling {r R K : ℝ} (hr : 0 < r) (hR : r < R)
    (F : Space5 → ℝ) (hbound : ∀ x, ‖F x‖ ≤ K * r⁻¹ ^ 4)
    (hout : ∀ x ∉ closedBall 0 r, F x = 0) :
    (∫ x in ball (0 : Space5) R, F x) ≤ K * (volume : Measure Space5).real (closedBall 0 1) * r := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball (closedBall_subset_ball hR)
    (fun x hx => hout x hx.2)]
  calc
    (∫ x in closedBall (0 : Space5) r, F x) ≤ ‖∫ x in closedBall (0 : Space5) r, F x‖ := le_abs_self _
    _ ≤ (volume : Measure Space5).real (closedBall 0 r) * (K * r⁻¹ ^ 4) :=
      by simpa only [mul_comm] using
        (norm_setIntegral_le_of_norm_le_const (μ := volume) (f := F)
          (isCompact_closedBall 0 r).measure_lt_top (fun x _ => hbound x))
    _ = K * (volume : Measure Space5).real (closedBall 0 1) * r := by
      rw [volume_scaled_ball hr.le]
      field_simp [hr.ne']

private theorem small_energies (R η : ℝ) (hR : 2 ≤ R) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 32 ∧
      (∫ x in ball (0 : Space5) R, |‖fderiv ℝ (perturbed r) x‖ ^ 2 - 1|) ≤ η ∧
      (∫ x in ball (0 : Space5) R, bumpHessSq (perturbed r) x) ≤ η := by
  obtain ⟨M, hM, hM1, hM2⟩ := bump_derivatives_bounded
  let V := (volume : Measure Space5).real (closedBall 0 1)
  let K := (1 + M) ^ 2 + 1 + 25 * M ^ 2
  let r := min (1 / 32) (η / (K * V + 1))
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKV : 0 ≤ K * V := mul_nonneg hK hV
  have hpos : 0 < K * V + 1 := by positivity
  have hr : 0 < r := lt_min (by norm_num) (div_pos hη hpos)
  have hr32 : r ≤ 1 / 32 := min_le_left _ _
  have hrR : r < R := by linarith
  have hrη : K * V * r ≤ η := by
    have h := (le_div_iff₀ hpos).mp (min_le_right (1 / 32) (η / (K * V + 1)))
    change r * (K * V + 1) ≤ η at h
    linarith
  have hinv : 1 ≤ r⁻¹ := (one_le_inv₀ hr).2 (by linarith)
  have hinv2 : r⁻¹ ≤ r⁻¹ ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hinv) (inv_nonneg.mpr hr.le)]
  have hone2 : 1 ≤ r⁻¹ ^ 2 := hinv.trans hinv2
  have hone4 : 1 ≤ r⁻¹ ^ 4 := one_le_pow₀ hinv
  have hgrad (x : Space5) : ‖fderiv ℝ (perturbed r) x‖ ≤ (1 + M) * r⁻¹ ^ 2 := by
    rw [perturbed_fderiv]
    have h : ‖fderiv ℝ (scaled r) x‖ ≤ r⁻¹ * M := by
      simpa using scaled_bound hr 1 hM1 x
    calc
      _ ≤ ‖coordinate‖ + ‖fderiv ℝ (scaled r) x‖ := norm_add_le _ _
      _ ≤ 1 + r⁻¹ * M := by rw [coordinate_norm]; linarith only [h]
      _ ≤ _ := by nlinarith [mul_nonneg hM (sub_nonneg.mpr hinv2)]
  have hgrad_bound (x : Space5) : ‖|‖fderiv ℝ (perturbed r) x‖ ^ 2 - 1|‖ ≤ K * r⁻¹ ^ 4 := by
    rw [Real.norm_eq_abs, abs_abs]
    calc
      _ ≤ ‖fderiv ℝ (perturbed r) x‖ ^ 2 + 1 := by rw [abs_le]; constructor <;> nlinarith
      _ ≤ ((1 + M) * r⁻¹ ^ 2) ^ 2 + r⁻¹ ^ 4 :=
        add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hgrad x) 2) hone4
      _ = ((1 + M) ^ 2 + 1) * r⁻¹ ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [K]; nlinarith [sq_nonneg M, sq_nonneg (1 + M)]) (by positivity)
  have hhess_bound (x : Space5) : ‖bumpHessSq (perturbed r) x‖ ≤ K * r⁻¹ ^ 4 := by
    have hterm (i j : Fin 5) :
        (iteratedFDeriv ℝ 2 (perturbed r) x
          (fun k => EuclideanSpace.single (if k = 0 then i else j) 1)) ^ 2 ≤ (r⁻¹ ^ 2 * M) ^ 2 := by
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (by positivity : 0 ≤ r⁻¹ ^ 2 * M), ← Real.norm_eq_abs, perturbed_second]
      have h := (iteratedFDeriv ℝ 2 (scaled r) x).le_opNorm
        (fun k => EuclideanSpace.single (if k = 0 then i else j) 1)
      exact (by simpa using h : _ ≤ ‖iteratedFDeriv ℝ 2 (scaled r) x‖).trans
        (scaled_bound hr 2 hM2 x)
    rw [Real.norm_of_nonneg (by unfold bumpHessSq; positivity)]
    calc
      _ ≤ ∑ _i : Fin 5, ∑ _j : Fin 5, (r⁻¹ ^ 2 * M) ^ 2 := by
        exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
      _ = (25 * M ^ 2) * r⁻¹ ^ 4 := by simp [Finset.sum_const]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [K]; nlinarith [sq_nonneg M, sq_nonneg (1 + M)]) (by positivity)
  refine ⟨r, hr, hr32, ?_, ?_⟩
  · refine (integral_le_scaling hr hrR _ hgrad_bound ?_).trans hrη
    intro x hx
    have hz : fderiv ℝ (scaled r) x = 0 := by
      have hm := congrArg norm (scaled_iterated_zero hr 1 hx)
      simpa using hm
    simp [perturbed_fderiv, hz, coordinate_norm]
  · refine (integral_le_scaling hr hrR _ hhess_bound ?_).trans hrη
    intro x hx
    simp [bumpHessSq, perturbed_second, scaled_iterated_zero hr 2 hx]

private def firstCenter : Space5 := (1 / 2 : ℝ) • direction
private def secondCenter : Space5 := (-(1 / 8) : ℝ) • direction
private def testPairs : Set (Space5 × Space5) :=
  ball firstCenter (1 / 32) ×ˢ ball secondCenter (1 / 32)

private theorem testPairs_positive : 0 < (volume : Measure (Space5 × Space5)).real testPairs := by
  apply ENNReal.toReal_pos
  · exact ne_of_gt ((isOpen_ball.prod isOpen_ball).measure_pos (μ := volume)
      ⟨(firstCenter, secondCenter), mem_ball_self (by norm_num), mem_ball_self (by norm_num)⟩)
  · apply ne_of_lt
    exact (measure_mono (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)).trans_lt
      ((isCompact_closedBall firstCenter (1 / 32)).prod
        (isCompact_closedBall secondCenter (1 / 32))).measure_lt_top

private theorem testPairs_bad {r R ε : ℝ} (hr : 0 < r) (hr32 : r ≤ 1 / 32) (hR : 2 ≤ R)
    (he : ε ≤ 1 / 4) : testPairs ⊆ counterexampleBadPairs (perturbed r) R ε := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hxD : dist x firstCenter < 1 / 32 := hx
  have hyD : dist y secondCenter < 1 / 32 := hy
  have hX : coordinate firstCenter = 1 / 2 := by simp [firstCenter, coordinate_direction]
  have hY : coordinate secondCenter = -(1 / 8) := by simp [secondCenter, coordinate_direction]
  have hxc : |coordinate x - 1 / 2| < 1 / 32 := by
    rw [← hX]
    exact (coordinate_diff_le x _).trans_lt hxD
  have hyc : |coordinate y - (-(1 / 8))| < 1 / 32 := by
    rw [← hY]
    exact (coordinate_diff_le y _).trans_lt hyD
  rw [abs_lt] at hxc hyc
  have hxn : ‖x‖ < 17 / 32 := by
    have hx' : ‖x - firstCenter‖ < 1 / 32 := by simpa [dist_eq_norm] using hxD
    have hc : ‖firstCenter‖ = 1 / 2 := by norm_num [firstCenter, norm_smul, direction_norm]
    have h := norm_add_le (x - firstCenter) firstCenter
    rw [sub_add_cancel, hc] at h
    linarith
  have hyn : ‖y‖ < 5 / 32 := by
    have hy' : ‖y - secondCenter‖ < 1 / 32 := by simpa [dist_eq_norm] using hyD
    have hc : ‖secondCenter‖ = 1 / 8 := by norm_num [secondCenter, norm_smul, direction_norm]
    have h := norm_add_le (y - secondCenter) secondCenter
    rw [sub_add_cancel, hc] at h
    linarith
  have hxcNorm : |coordinate x| ≤ ‖x‖ := by simpa [map_zero, dist_zero_right] using coordinate_diff_le x 0
  have hycNorm : |coordinate y| ≤ ‖y‖ := by simpa [map_zero, dist_zero_right] using coordinate_diff_le y 0
  have hux : perturbed r x = coordinate x := by
    have hxout : r ≤ ‖x‖ := hr32.trans (by linarith [le_abs_self (coordinate x)])
    simp [perturbed, scaled_zero hr hxout]
  have huy : perturbed r y = coordinate y := by
    have hyout : r ≤ ‖y‖ := hr32.trans (by linarith [neg_le_abs (coordinate y)])
    simp [perturbed, scaled_zero hr hyout]
  have hu0 : perturbed r ((0 : ℝ) • direction) = 1 := by
    have h : unitBump 0 = 1 := unitBump.one_of_mem_closedBall (by norm_num [unitBump])
    simp [perturbed, scaled, h]
  have hur : perturbed r (r • direction) = r := by
    have hn : ‖r • direction‖ = r := by simp [norm_smul, direction_norm, Real.norm_of_nonneg hr.le]
    simp [perturbed, scaled_zero hr hn.ge, coordinate_direction]
  have hcont : Continuous (fun t : ℝ => perturbed r (t • direction)) :=
    (perturbed_smooth r).continuous.comp (continuous_id.smul continuous_const)
  have htarget : perturbed r x ∈ Icc (perturbed r (r • direction)) (perturbed r ((0 : ℝ) • direction)) := by
    rw [hux, hur, hu0]
    exact ⟨by linarith [hxc.1], by linarith [hxc.2]⟩
  obtain ⟨t, ht, htval⟩ := intermediate_value_Icc' hr.le hcont.continuousOn htarget
  have hzn : ‖t • direction‖ = t := by simp [norm_smul, direction_norm, Real.norm_of_nonneg ht.1]
  have hz : t • direction ∈ {z ∈ ball 0 R | perturbed r z = perturbed r x} := by
    exact ⟨by rw [mem_ball, dist_zero_right, hzn]; linarith [ht.2], htval⟩
  have hdist := infDist_le_dist_of_mem (x := y) hz
  have hyz : dist y (t • direction) ≤ ‖y‖ + t := by
    calc
      _ ≤ ‖y‖ + ‖t • direction‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
      _ = _ := by rw [hzn]
  have hdiff : 9 / 16 < |perturbed r y - perturbed r x| := by
    rw [huy, hux]
    linarith [neg_le_abs (coordinate y - coordinate x), hxc.1, hyc.2]
  have hxball : x ∈ ball (0 : Space5) 1 := by rw [mem_ball, dist_zero_right]; linarith
  have hyball : y ∈ ball (0 : Space5) 1 := by rw [mem_ball, dist_zero_right]; linarith
  refine ⟨hxball, hyball, ?_⟩
  exact lt_of_lt_of_le (by linarith [ht.2] : ε <
    |perturbed r y - perturbed r x| - infDist y {z ∈ ball 0 R | perturbed r z = perturbed r x})
    (le_abs_self _)

private theorem gradSq_eq (u : Space5 → ℝ) (x : Space5) :
    OMA.S_mo_233882.gradSq 5 u x = ‖fderiv ℝ u x‖ ^ 2 := by
  simpa only [OMA.S_mo_233882.gradSq, EuclideanSpace.basisFun_apply] using
    ((EuclideanSpace.basisFun (Fin 5) ℝ).norm_dual (fderiv ℝ u x)).symm

private theorem hessSq_eq (u : Space5 → ℝ) (x : Space5) :
    OMA.S_mo_233882.hessSq 5 u x = bumpHessSq u x := by
  have hargs (i j : Fin 5) :
      (![EuclideanSpace.single i 1, EuclideanSpace.single j 1] : Fin 2 → Space5) =
        (fun k => EuclideanSpace.single (if k = 0 then i else j) 1) :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  simp only [OMA.S_mo_233882.hessSq, bumpHessSq, hargs]

private theorem integrableOn_ball_two {f : Space5 → ℝ} (hf : Continuous f) :
    IntegrableOn f (ball 0 2) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set
    ball_subset_closedBall

private theorem grad_integrable {u : Space5 → ℝ} (hu : ContDiff ℝ ∞ u) :
    IntegrableOn (fun x => |OMA.S_mo_233882.gradSq 5 u x - 1|) (ball 0 2) := by
  simp_rw [gradSq_eq]
  exact integrableOn_ball_two (((hu.continuous_fderiv (by simp)).norm.pow 2).sub
    continuous_const).abs

private theorem hess_integrable {u : Space5 → ℝ} (hu : ContDiff ℝ ∞ u) :
    IntegrableOn (OMA.S_mo_233882.hessSq 5 u) (ball 0 2) := by
  apply integrableOn_ball_two
  unfold OMA.S_mo_233882.hessSq
  have hd : Continuous (iteratedFDeriv ℝ 2 u) :=
    hu.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_eval_const ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]).comp
      hd).pow 2

end

end Mo233882Counterexample

open Mo233882Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233882.main) := by
  intro hmain
  let ε := min (1 / 4) (volume : Measure (Space5 × Space5)).real testPairs
  have hε : 0 < ε := lt_min (by norm_num) testPairs_positive
  obtain ⟨η, hη, hconclusion⟩ := hmain 5 ε hε
  obtain ⟨r, hr, hr32, hgrad, hhess⟩ := small_energies 2 η le_rfl hη
  have hu := perturbed_smooth r
  have hbad : volume (counterexampleBadPairs (perturbed r) 2 ε) < ENNReal.ofReal ε :=
    hconclusion (perturbed r) hu.contDiffOn (grad_integrable hu) (hess_integrable hu)
      (by simpa only [gradSq_eq] using hgrad) (by simpa only [hessSq_eq] using hhess)
  have hfinite : volume testPairs ≠ (⊤ : ℝ≥0∞) := by
    intro h
    have hp := testPairs_positive
    simp [measureReal_def, h] at hp
  refine not_lt_of_ge ?_ hbad
  calc
    ENNReal.ofReal ε ≤ ENNReal.ofReal ((volume : Measure (Space5 × Space5)).real testPairs) :=
      ENNReal.ofReal_le_ofReal (min_le_right _ _)
    _ = volume testPairs := ENNReal.ofReal_toReal hfinite
    _ ≤ volume (counterexampleBadPairs (perturbed r) 2 ε) :=
      measure_mono (testPairs_bad hr hr32 le_rfl (min_le_left _ _))
