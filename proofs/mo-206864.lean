import OMAStatements.S_mo_206864
import Mathlib

open MeasureTheory Filter Topology Metric

theorem OMA.solution : type_of% @OMA.S_mo_206864.main := by
  intro N hN
  set p : ℝ := 2 * (N : ℝ) / ((N : ℝ) - 2) with hp_def
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < p := by rw [hp_def]; apply div_pos <;> linarith
  let F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t =>
    |t| ^ p * min 1 (max 0 ((‖x‖ + 1) * (t - 1)))
  have hFnn : ∀ x t, 0 ≤ F x t := fun x t =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg t) p) (le_min zero_le_one (le_max_left _ _))
  have hF0 : ∀ x, F x 0 = 0 := fun x => by simp [F, Real.zero_rpow hp.ne']
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let e : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let c : ℕ → EuclideanSpace ℝ (Fin N) := fun k => ((k : ℝ) + 1) • e
  have hc : ∀ k, ‖c k‖ = k + 1 := by
    intro k
    simp only [c]
    rw [norm_smul, he, Real.norm_eq_abs, abs_of_pos (by positivity), mul_one]
  let s : ℕ → ℝ := fun k => 1 + 1 / ((k : ℝ) + 1)
  have hs1 : ∀ k, 1 ≤ s k := by
    intro k
    have : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
    simp only [s]
    linarith
  have hs2 : ∀ k, s k ≤ 2 := fun k => by
    simp only [s]
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    linarith
  let u : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun k x => φ (x - c k)
  let v : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun k x => s k * φ (x - c k)
  have hu_sm : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (u k) := fun k =>
    φ.contDiff.comp (contDiff_id.sub contDiff_const)
  have hu_cs : ∀ k, HasCompactSupport (u k) := fun k =>
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight (c k))
  have hv_sm : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (v k) := fun k => contDiff_const.mul (hu_sm k)
  have hv_cs : ∀ k, HasCompactSupport (v k) := fun k => (hu_cs k).mul_left
  have hFcont : ∀ w : EuclideanSpace ℝ (Fin N) → ℝ, Continuous w →
      Continuous (fun x => F x (w x)) := by
    intro w hw
    exact ((continuous_abs.comp hw).rpow_const (fun _ => Or.inr hp.le)).mul
      (continuous_const.min (continuous_const.max
        ((continuous_norm.add continuous_const).mul (hw.sub continuous_const))))
  have hint : ∀ w : EuclideanSpace ℝ (Fin N) → ℝ, Continuous w → HasCompactSupport w →
      Integrable (fun x => F x (w x)) := by
    intro w hw hcs
    refine (hFcont w hw).integrable_of_hasCompactSupport (hcs.mono' ?_)
    intro x hx
    apply subset_tsupport
    intro h0
    apply hx
    show F x (w x) = 0
    rw [h0, hF0]
  set A : ℝ := ∫ x, ‖fderiv ℝ φ x‖ ^ 2 with hA
  have hA0 : 0 ≤ A := integral_nonneg fun x => by positivity
  have hdu : ∀ k, ∫ x, ‖fderiv ℝ (u k) x‖ ^ 2 = A := by
    intro k
    have : (fun x => ‖fderiv ℝ (u k) x‖ ^ 2) = fun x => ‖fderiv ℝ φ (x - c k)‖ ^ 2 := by
      funext x
      simp only [u]
      rw [fderiv_comp_sub (c k)]
    rw [this, integral_sub_right_eq_self (fun y => ‖fderiv ℝ φ y‖ ^ 2) (c k)]
  have hscale : ∀ k (a : ℝ), ∫ x, ‖fderiv ℝ (fun y => a * u k y) x‖ ^ 2 = a ^ 2 * A := by
    intro k a
    have : (fun x => ‖fderiv ℝ (fun y => a * u k y) x‖ ^ 2) =
        fun x => a ^ 2 * ‖fderiv ℝ (u k) x‖ ^ 2 := by
      funext x
      have hd : DifferentiableAt ℝ (u k) x :=
        ((hu_sm k).differentiable (by simp)).differentiableAt
      rw [fderiv_const_mul hd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [this, integral_const_mul, hdu]
  refine ⟨F, ?_, ?_, ?_, u, v, ?_, ?_, ⟨4 * A, ?_⟩, ?_, ?_⟩
  · intro x
    exact (continuous_abs.rpow_const (fun _ => Or.inr hp.le)).mul
      (continuous_const.min (continuous_const.max (continuous_const.mul
        (continuous_id.sub continuous_const))))
  · intro t
    exact (continuous_const.mul (continuous_const.min (continuous_const.max
      ((continuous_norm.add continuous_const).mul continuous_const)))).measurable
  · intro x t
    have hm0 : 0 ≤ min 1 (max 0 ((‖x‖ + 1) * (t - 1))) := le_min zero_le_one (le_max_left _ _)
    have hm1 : min 1 (max 0 ((‖x‖ + 1) * (t - 1))) ≤ 1 := min_le_left _ _
    have hr : 0 ≤ |t| ^ p := Real.rpow_nonneg (abs_nonneg t) p
    show |(|t| ^ p * min 1 (max 0 ((‖x‖ + 1) * (t - 1))))| ≤ |t| ^ p
    rw [abs_of_nonneg (mul_nonneg hr hm0)]
    calc _ ≤ |t| ^ p * 1 := mul_le_mul_of_nonneg_left hm1 hr
      _ = _ := mul_one _
  · intro k
    exact ⟨hu_sm k, hu_cs k, hv_sm k, hv_cs k⟩
  · intro k
    exact ⟨hint _ (hu_sm k).continuous (hu_cs k), hint _ (hv_sm k).continuous (hv_cs k)⟩
  · intro k
    refine ⟨by rw [hdu]; linarith, ?_⟩
    have := hscale k (s k)
    simp only [v]
    rw [this]
    have h4 : s k ^ 2 ≤ 4 := by nlinarith [hs1 k, hs2 k]
    nlinarith
  · have hfun : (fun k : ℕ => ∫ x, ‖fderiv ℝ (fun y => u k y - v k y) x‖ ^ 2) =
        fun k : ℕ => (1 / ((k : ℝ) + 1)) ^ 2 * A := by
      funext k
      have : (fun y => u k y - v k y) = fun y => (-(1 / ((k : ℝ) + 1))) * u k y := by
        funext y; simp only [u, v, s]; ring
      rw [this, hscale, neg_sq]
    rw [hfun]
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).mul_const A
    simpa using this
  · set ε : ℝ := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin N)) (1 / 2)) with hε
    have hεpos : 0 < ε := by
      rw [hε, measureReal_def]
      exact ENNReal.toReal_pos (measure_closedBall_pos _ _ (by norm_num)).ne'
        measure_closedBall_lt_top.ne
    refine ⟨ε, hεpos, fun k => ?_⟩
    have hFu : (fun x => F x (u k x)) = fun _ => 0 := by
      funext x
      have h1 : φ (x - c k) ≤ 1 := φ.le_one
      have h2 : (‖x‖ + 1) * (φ (x - c k) - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      simp only [F, u, max_eq_left h2, min_eq_right zero_le_one, mul_zero]
    have hGv : ε ≤ ∫ x, F x (v k x) := by
      have hmeas : MeasurableSet (closedBall (c k) (1 / 2)) := measurableSet_closedBall
      have hεk : ε = ∫ x, (closedBall (c k) (1 / 2)).indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) x := by
        rw [integral_indicator_one hmeas, hε, measureReal_def, measureReal_def,
          Measure.addHaar_closedBall_center volume (c k)]
      rw [hεk]
      refine integral_mono ((integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne).integrable_indicator hmeas)
        (hint _ (hv_sm k).continuous (hv_cs k)) (fun x => ?_)
      · by_cases hx : x ∈ closedBall (c k) (1 / 2)
        · rw [Set.indicator_of_mem hx]
          have hφ1 : φ (x - c k) = 1 := by
            apply φ.one_of_mem_closedBall
            rw [mem_closedBall, dist_zero_right]
            rw [mem_closedBall, dist_eq_norm] at hx
            exact hx
          have hxn : (k : ℝ) ≤ ‖x‖ := by
            have h1 : ‖c k‖ ≤ ‖x‖ + ‖x - c k‖ := by
              have := norm_sub_le x (x - c k)
              simp only [sub_sub_cancel] at this
              linarith
            rw [mem_closedBall, dist_eq_norm] at hx
            rw [hc k] at h1
            linarith
          have hge : 1 ≤ (‖x‖ + 1) * (s k * 1 - 1) := by
            simp only [s]
            rw [mul_one, add_sub_cancel_left, mul_one_div, le_div_iff₀ (by positivity)]
            linarith
          show (1 : ℝ) ≤ |s k * φ (x - c k)| ^ p *
            min 1 (max 0 ((‖x‖ + 1) * (s k * φ (x - c k) - 1)))
          rw [hφ1, max_eq_right (by linarith), min_eq_left hge, mul_one, mul_one,
            abs_of_pos (by linarith [hs1 k])]
          exact Real.one_le_rpow (hs1 k) hp.le
        · rw [Set.indicator_of_notMem hx]
          exact hFnn _ _
    show ε ≤ |(∫ x, F x (u k x)) - ∫ x, F x (v k x)|
    rw [hFu, integral_zero, zero_sub, abs_neg]
    exact hGv.trans (le_abs_self _)
