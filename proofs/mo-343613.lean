import OMAStatements.S_mo_343613

open MeasureTheory OMA.S_mo_343613
open scoped ContDiff

lemma OMA.flatChartTwo {M : Set (E 2)} (hM : IsOpen M) {x : E 2} (hx : x ∈ M) :
    HasMeanCurvatureAt 2 M x 0 := by
  let U := (fun u : E 2 => x + u) ⁻¹' M
  have hU : IsOpen U := hM.preimage (continuous_const.add continuous_id)
  have hzero : (0 : E 2) ∈ U := by simpa [U] using hx
  refine ⟨U, M, LinearIsometry.id, fun _ => 0, hU, hzero, hM, hx,
    contDiffOn_const, rfl, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · ext y
    simp only [LinearIsometry.id_apply, add_zero, Set.inter_self, Set.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hy
      have hxy : x + (y - x) = y := by abel
      refine ⟨y - x, ?_, hxy⟩
      change x + (y - x) ∈ M
      rwa [hxy]
  · simp

lemma OMA.flatCurvatureTwo {M : Set (E 2)} {x H : E 2}
    (h : HasMeanCurvatureAt 2 M x H) : H = 0 := by
  rcases h with ⟨U, V, L, f, hU, h0, hV, hx, hf, hf0, hd, ho, himg, rfl⟩
  have hsurj : Function.Surjective L :=
    LinearMap.surjective_of_injective (f := L.toLinearMap) L.injective
  have hz : Set.EqOn f (fun _ => 0) U := by
    intro u hu
    obtain ⟨v, hv⟩ := hsurj (f u)
    have hh := ho u hu v
    rw [hv] at hh
    simpa using hh
  rw [iteratedFDerivWithin_congr hz h0 2]
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343613.main) := by
  classical
  intro h
  obtain ⟨ε, hε, hbound⟩ := h 2 2
  let r : ℝ := ((2 : ℝ) ^ 2019)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    apply inv_lt_one_of_one_lt₀
    exact one_lt_pow₀ (by norm_num) (by decide)
  let M := Metric.ball (0 : E 2) r
  have hs : IsSmoothSubmanifold 2 M := fun _ hx => ⟨0, OMA.flatChartTwo Metric.isOpen_ball hx⟩
  have hm0 : (0 : E 2) ∈ M := Metric.mem_ball_self hr
  have hD : M ∩ Metric.ball (0 : E 2) 1 = M :=
    Set.inter_eq_left.mpr (Metric.ball_subset_ball hr1.le)
  have hcurv (x : E 2) : meanCurvature 2 M x = 0 := by
    unfold meanCurvature
    split
    · rename_i hx
      exact OMA.flatCurvatureTwo (Classical.choose_spec hx)
    · rfl
  have hh := hbound M hs hm0 (by simp [hcurv])
  change ((2 : ENNReal) ^ (2019 : ℕ))⁻¹ * volume (Metric.ball (0 : E 2) 1) ≤
    Measure.euclideanHausdorffMeasure 2 (M ∩ Metric.ball (0 : E 2) 1) at hh
  rw [hD, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hh
  have hrENN : ENNReal.ofReal r = ((2 : ENNReal) ^ (2019 : ℕ))⁻¹ := by
    dsimp [r]
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      show ENNReal.ofReal (2 : ℝ) = (2 : ENNReal) by norm_num]
  have hvol : volume M = ENNReal.ofReal (r ^ 2) * volume (Metric.ball (0 : E 2) 1) := by
    simpa [M, finrank_euclideanSpace] using
      Measure.addHaar_ball_of_pos volume (0 : E 2) hr
  have hp := Metric.measure_ball_pos (volume : Measure (E 2)) (0 : E 2) zero_lt_one
  have ht : volume (Metric.ball (0 : E 2) 1) < ⊤ := measure_ball_lt_top
  have hlt : ENNReal.ofReal (r ^ 2) < ENNReal.ofReal r := by
    apply ENNReal.ofReal_lt_ofReal_iff hr |>.2
    nlinarith [mul_pos hr (sub_pos.mpr hr1)]
  rw [hvol, ← hrENN] at hh
  apply (not_lt_of_ge hh)
  simpa only [mul_comm] using ENNReal.mul_lt_mul_right hp.ne' ht.ne hlt