import OMAReductions.R_mo_117478_R1

/-! mo-117478.R1.H3. The statement's `admissible` quantifies over `u` with `ContDiff ℝ ⊤ u`, and in
Mathlib `(⊤ : WithTop ℕ∞) = ω`, so these `u` are analytic. An analytic function on the connected
space with compact support vanishes near a far point and hence everywhere (identity theorem), so
the defining inequality reads `0 ≤ C * 0` and `admissible s = Set.Ici 0` for every `s`. Then `c = 0`, `r < 0`, and `f = 0` with `m = e` the indicator of a unit ball inside the half-space works. -/

namespace MO117478
open OMA.S_mo_117478 MeasureTheory

/-- `ContDiff ℝ ⊤` is analyticity (`⊤ = ω`): a compactly supported such function vanishes. -/
theorem eq_zero_of_analytic (u : Space → ℝ) (hu : ContDiff ℝ ⊤ u) (hc : HasCompactSupport u) :
    u = 0 := by
  have han : AnalyticOnNhd ℝ u Set.univ := hu.analyticOnNhd
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
  let x₀ : Space := EuclideanSpace.single 0 (|R| + 1)
  have hx₀ : x₀ ∉ tsupport u := by
    intro hx
    have h1 := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : ‖x₀‖ = |R| + 1 := by
      simp [x₀, abs_of_pos (by positivity : (0:ℝ) < |R| + 1)]
    have := le_abs_self R
    linarith
  have hev : u =ᶠ[nhds x₀] 0 := notMem_tsupport_iff_eventuallyEq.mp hx₀
  funext x
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ x₀) hev (Set.mem_univ x)

/-- Every nonnegative constant is admissible, on every set. -/
theorem admissible_eq (s : Set Space) : admissible s = Set.Ici 0 := by
  ext C
  simp only [admissible, Set.mem_ofPred_eq, Set.mem_Ici]
  refine ⟨fun h => h.1, fun hC => ⟨hC, fun u hu hc => ?_⟩⟩
  rw [eq_zero_of_analytic u hu hc]
  simp [den]

end MO117478

open OMA.S_mo_117478 MO117478 MeasureTheory in
theorem OMA.solution : OMA.R_mo_117478_R1.H3 := by
  intro c hc C hC r hr
  rw [admissible_eq] at hc hC
  have hc0 : c = 0 := hc.unique isLeast_Ici
  subst hc0
  let p : Space := EuclideanSpace.single 0 2
  let B : Set Space := Metric.ball p 1
  let m : Space → ℝ := B.indicator 1
  have hBm : MeasurableSet B := measurableSet_ball
  have hBhalf : B ⊆ half := by
    intro x hx
    have h1 : dist x p < 1 := hx
    have h2 : |x 0 - p 0| ≤ dist x p := by
      rw [EuclideanSpace.dist_eq]
      calc |x 0 - p 0| = Real.sqrt ((x 0 - p 0) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (∑ i, dist (x i) (p i) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [Fin.sum_univ_three, Real.dist_eq, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, sq_abs]
          nlinarith [sq_nonneg (x 1 - p 1), sq_nonneg (x 2 - p 2)]
    have hp0 : p 0 = 2 := by simp [p]
    show 0 < x 0
    rw [hp0] at h2
    have := abs_lt.mp (lt_of_le_of_lt h2 h1)
    linarith
  have hBfin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hBpos : 0 < volume B := Metric.measure_ball_pos _ _ one_pos
  have hmint : Integrable m := (integrable_indicator_iff hBm).mpr (integrableOn_const hBfin)
  have hval : (∫ x in half, m x) = (volume B).toReal := by
    rw [integral_indicator_one hBm, measureReal_def, Measure.restrict_apply hBm,
      Set.inter_eq_left.mpr hBhalf]
  have hpos : 0 < (volume B).toReal := ENNReal.toReal_pos hBpos.ne' hBfin
  have hden : 0 < den (∫ x in half, m x) (∫ x in half, m x) := by
    rw [hval]; unfold den; positivity
  refine ⟨fun _ => 0, m, m, integrable_zero _ _ _, hmint, hmint, hden, ?_, fun n => ?_⟩
  · simp only [integral_zero]
    nlinarith
  · simp only [integral_zero]
    have hC' : 0 ≤ C := hC
    unfold den
    exact mul_nonneg hC' (by positivity)
