import OMAStatements.S_mo_277491

open MeasureTheory Filter Metric Set
open scoped ENNReal Topology
open OMA.S_mo_277491

namespace OMA.Counterexample277491

abbrev E := EuclideanSpace ℝ (Fin 1)

lemma weighted_ball (e : E ≃ₗᵢ[ℝ] ℝ) (w : E → ℝ) {x : E} {r a : ℝ}
    (h : ∀ z ∈ ball x r, w z = a) :
    weightedMeasure w (ball x r) = ENNReal.ofReal a * ENNReal.ofReal (2 * r) := by
  have hv : volume (ball x r) = ENNReal.ofReal (2 * r) := by
    rw [← e.isometry.preimage_ball x r,
      e.measurePreserving.measure_preimage measurableSet_ball.nullMeasurableSet, Real.volume_ball]
  rw [weightedMeasure, withDensity_apply _ measurableSet_ball]
  calc
    _ = ∫⁻ _ in ball x r, ENNReal.ofReal a :=
      setLIntegral_congr_fun measurableSet_ball fun z hz => congrArg ENNReal.ofReal (h z hz)
    _ = _ := by rw [setLIntegral_const, hv]

lemma level_set (s : Set E) {t : ℝ} (ht : 0 ≤ t) :
    {y | t < |s.indicator (fun _ => (1 : ℝ)) y|} = if t < 1 then s else ∅ := by
  classical
  ext y
  by_cases hy : y ∈ s <;> by_cases h : t < 1 <;> simp [hy, h, ht.not_gt]

lemma level_finite {μ : Measure E} {s : Set E} (hs : μ s < ⊤) {t : ℝ} (ht : 0 < t) :
    μ {y | t < |s.indicator (fun _ => (1 : ℝ)) y|} < ⊤ := by
  rw [level_set s ht.le]
  split <;> simp_all

lemma vanishes (c : E) (r : ℝ) :
    Tendsto ((ball c r).indicator (fun _ => (1 : ℝ))) (cocompact E) (𝓝 0) := by
  classical
  apply tendsto_const_nhds.congr'
  filter_upwards [(isCompact_closedBall c r).compl_mem_cocompact] with x hx
  exact (indicator_of_notMem (fun h => hx (ball_subset_closedBall h)) _).symm

lemma star_subset {μ : Measure E} {s : Set E} {r : ℝ} (hr : 0 ≤ r)
    (hm : μ s ≤ μ (ball 0 r)) : setStar μ s ⊆ ball 0 r := by
  apply ball_subset_ball
  exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨hr, hm⟩

-- A candidate radius bounds the rearranged indicator at every positive level.
lemma rearr_bound {μ : Measure E} {s : Set E} {r : ℝ} (hr : 0 ≤ r)
    (hm : μ s ≤ μ (ball 0 r)) (x : E) :
    symmDec μ (s.indicator (fun _ => (1 : ℝ))) x ≤
      (ball 0 r).indicator (fun _ => (1 : ℝ≥0∞)) x := by
  classical
  have hempty : setStar μ ∅ = ∅ := by
    have h := star_subset (μ := μ) (s := ∅) (r := 0) le_rfl (by simp)
    simpa using h
  let a := (ball (0 : E) r).indicator (fun _ => (1 : ℝ≥0∞)) x
  unfold symmDec
  calc
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), (Iio (1 : ℝ)).indicator (fun _ => a) t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
      rw [level_set s (le_of_lt ht)]
      by_cases h : t < 1
      · rw [if_pos h, indicator_of_mem (show t ∈ Iio 1 from h)]
        by_cases hx : x ∈ setStar μ s
        · simp [hx, a, star_subset hr hm hx]
        · simp [hx]
      · simp [h, hempty]
    _ = a := by
      rw [lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
        inter_comm, Ioi_inter_Iio, Real.volume_Ioo]
      norm_num

lemma original_value (μ : Measure E) {A K : Set E} (hA : MeasurableSet A)
    (hd : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ K) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal
      (A.indicator (fun _ => (1 : ℝ)) x * A.indicator (fun _ => (1 : ℝ)) y *
        K.indicator (fun _ => (1 : ℝ)) (x - y)) ∂μ ∂μ) = μ A * μ A := by
  classical
  calc
    _ = ∫⁻ x, A.indicator (fun _ => μ A) x ∂μ := by
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ A
      · simp only [indicator_of_mem hx]
        rw [← lintegral_indicator_fun_one (μ := μ) hA]
        apply lintegral_congr
        intro y
        by_cases hy : y ∈ A
        · simp [hy, hd x hx y hy]
        · simp [hy]
      · simp [hx]
    _ = _ := lintegral_indicator_const hA _

-- For each x in the outer ball, only y in the unit ball around x can contribute.
lemma rearr_value (μ : Measure E) {A : Set E} (hA : μ A ≤ μ (ball 0 2))
    (hnear : ∀ x ∈ ball (0 : E) 2, μ (ball x 1) = 2) :
    (∫⁻ x, ∫⁻ y, symmDec μ (A.indicator (fun _ => (1 : ℝ))) x *
      symmDec μ (A.indicator (fun _ => (1 : ℝ))) y *
      symmDec μ ((ball (0 : E) 1).indicator (fun _ => (1 : ℝ))) (x - y) ∂μ ∂μ) ≤
      2 * μ (ball 0 2) := by
  classical
  let p := symmDec μ (A.indicator (fun _ => (1 : ℝ)))
  let q := symmDec μ ((ball (0 : E) 1).indicator (fun _ => (1 : ℝ)))
  have hp (x : E) : p x ≤ (ball 0 2).indicator (fun _ => (1 : ℝ≥0∞)) x :=
    rearr_bound (by norm_num) hA x
  have hp1 (x : E) : p x ≤ 1 := by
    apply (hp x).trans
    by_cases hx : x ∈ ball (0 : E) 2 <;> simp [hx]
  have hq (x y : E) : q (x - y) ≤ (ball x 1).indicator (fun _ => (1 : ℝ≥0∞)) y := by
    have hd : x - y ∈ ball (0 : E) 1 ↔ y ∈ ball x 1 := by
      simp only [mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm x y]
    have h := rearr_bound (μ := μ) (s := ball 0 1) (r := 1) (by norm_num) le_rfl (x - y)
    by_cases hy : y ∈ ball x 1
    · simpa only [indicator_of_mem hy, indicator_of_mem (hd.mpr hy)] using h
    · simpa only [indicator_of_notMem hy, indicator_of_notMem (mt hd.mp hy)] using h
  change (∫⁻ x, ∫⁻ y, p x * p y * q (x - y) ∂μ ∂μ) ≤ _
  calc
    _ ≤ ∫⁻ x, (ball (0 : E) 2).indicator (fun _ => (2 : ℝ≥0∞)) x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ ball (0 : E) 2
      · rw [indicator_of_mem hx]
        have hv : (∫⁻ y, (ball x 1).indicator (fun _ => (1 : ℝ≥0∞)) y ∂μ) = 2 :=
          (lintegral_indicator_fun_one measurableSet_ball).trans (hnear x hx)
        apply le_trans ?_ hv.le
        apply lintegral_mono
        intro y
        simpa only [one_mul] using mul_le_mul' (mul_le_mul' (hp1 x) (hp1 y)) (hq x y)
      · have hzero : p x = 0 := by simpa [hx] using hp x
        simp [hx, hzero]
    _ = _ := lintegral_indicator_const measurableSet_ball _

end OMA.Counterexample277491

open OMA.Counterexample277491

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277491.main) := by
  classical
  intro h
  let e : E ≃ₗᵢ[ℝ] ℝ := (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
  let w : E → ℝ := fun x => 1 + 3 * min 1 (max 0 (e x - 3))
  let μ := weightedMeasure w
  let c := e.symm (21 / 2)
  let A := ball c (1 / 2 : ℝ)
  let K := ball (0 : E) 1
  let f := A.indicator (fun _ => (1 : ℝ))
  let k := K.indicator (fun _ => (1 : ℝ))
  have hw : Continuous w := by
    dsimp only [w]
    fun_prop
  have hwpos (x : E) : 0 < w x := by
    dsimp only [w]
    positivity
  have hflat {z : E} (hz : dist z 0 ≤ 3) : w z = 1 := by
    have hdist : dist (e z) (e 0) ≤ 3 := by rwa [e.isometry.dist_eq]
    rw [map_zero, Real.dist_eq, sub_zero] at hdist
    have hz' : e z - 3 ≤ 0 := sub_nonpos.mpr (abs_le.mp hdist).2
    simp [w, max_eq_left hz']
  have hA : μ A = 4 := by
    have hhigh (z : E) (hz : z ∈ A) : w z = 4 := by
      have hdist : dist (e z) (e c) < 1 / 2 := by rwa [e.isometry.dist_eq]
      rw [show e c = 21 / 2 by simp [c], Real.dist_eq] at hdist
      have hz' : 1 ≤ e z - 3 := by linarith [(abs_lt.mp hdist).1]
      have hmax : 1 ≤ max 0 (e z - 3) := hz'.trans (le_max_right _ _)
      norm_num [w, min_eq_left hmax]
    change weightedMeasure w (ball c (1 / 2)) = 4
    rw [weighted_ball e w hhigh]
    norm_num
  have hB : μ (ball 0 2) = 4 := by
    change weightedMeasure w (ball 0 2) = 4
    rw [weighted_ball e w (a := 1) (fun z hz => hflat (by linarith [mem_ball.mp hz]))]
    norm_num
  have hnear (x : E) (hx : x ∈ ball (0 : E) 2) : μ (ball x 1) = 2 := by
    change weightedMeasure w (ball x 1) = 2
    rw [weighted_ball e w (a := 1) (fun z hz => hflat (by
      linarith [mem_ball.mp hz, mem_ball.mp hx, dist_triangle z x 0]))]
    norm_num
  have hK : μ K = 2 := hnear 0 (mem_ball_self (by norm_num))
  have hdiff (x : E) (hx : x ∈ A) (y : E) (hy : y ∈ A) : x - y ∈ K := by
    change dist (x - y) 0 < 1
    rw [dist_zero_right, ← dist_eq_norm]
    change dist x c < 1 / 2 at hx
    change dist y c < 1 / 2 at hy
    linarith [dist_triangle_right x y c]
  have hf : Measurable f := measurable_const.indicator measurableSet_ball
  have hk : Measurable k := measurable_const.indicator measurableSet_ball
  have hnonneg (S : Set E) (x : E) : 0 ≤ S.indicator (fun _ => (1 : ℝ)) x := by
    by_cases hx : x ∈ S <;> simp [hx]
  have hAfin : μ A < ⊤ := by rw [hA]; norm_num
  have hKfin : μ K < ⊤ := by rw [hK]; norm_num
  have htest := h 1 (by norm_num) w hw hwpos f f k hf hf hk
    (hnonneg A) (hnonneg A) (hnonneg K)
    (vanishes c _) (vanishes c _) (vanishes 0 _)
    (fun _ ht => level_finite hAfin ht) (fun _ ht => level_finite hAfin ht)
    (fun _ ht => level_finite hKfin ht)
  have hle := (original_value μ measurableSet_ball hdiff).ge.trans
    (htest.trans (rearr_value μ (A := A) (by rw [hA, hB]) hnear))
  rw [hA, hB] at hle
  norm_num at hle
