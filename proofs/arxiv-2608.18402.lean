import OMAStatements.S_arxiv_2608_18402
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_18402.main := by
  intro d P hP β c r hsym hball
  by_contra hlt
  push Not at hlt
  set f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => (2 : ℝ) • β - x with hf
  have hfm : Measurable f := by fun_prop
  have hpre : f ⁻¹' Metric.closedBall c r = Metric.closedBall ((2 : ℝ) • β - c) r := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, hf]
    rw [← norm_neg]
    congr! 2
    abel
  have hB' : P (Metric.closedBall ((2 : ℝ) • β - c) r) = P (Metric.closedBall c r) := by
    rw [← hpre, ← MeasureTheory.Measure.map_apply hfm Metric.isClosed_closedBall.measurableSet, hsym]
  have hdisj : Disjoint (Metric.closedBall c r) (Metric.closedBall ((2 : ℝ) • β - c) r) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [Metric.mem_closedBall, dist_eq_norm] at hx hx'
    have : ‖c - ((2 : ℝ) • β - c)‖ ≤ r + r := by
      calc ‖c - ((2 : ℝ) • β - c)‖ = ‖(c - x) + (x - ((2 : ℝ) • β - c))‖ := by congr 1; abel
        _ ≤ ‖c - x‖ + ‖x - ((2 : ℝ) • β - c)‖ := norm_add_le _ _
        _ ≤ r + r := by rw [norm_sub_rev]; linarith
    have e : c - ((2 : ℝ) • β - c) = (2 : ℝ) • (c - β) := by
      rw [smul_sub, two_smul, two_smul]; abel
    rw [e, norm_smul] at this
    norm_num at this
    linarith
  have hu := MeasureTheory.measure_union hdisj Metric.isClosed_closedBall.measurableSet (μ := P)
  rw [hB'] at hu
  have h1 : P (Metric.closedBall c r ∪ Metric.closedBall ((2 : ℝ) • β - c) r) ≤ 1 := MeasureTheory.prob_le_one
  have h2 := ENNReal.add_lt_add hball hball
  rw [ENNReal.add_halves] at h2
  rw [hu] at h1
  exact absurd h1 (not_le.2 h2)
