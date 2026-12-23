import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Problem: Erdős Problem 99 (Step R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1)
-- Credit: @Stratkoss

/-!
# Unpinned vertices have non-collinear contacts (`Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1`)

Credit: `@Stratkoss`

If the contacts at an unpinned vertex are collinear, a velocity perpendicular
to their line at that vertex alone contradicts pinned rigidity.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro A D V hrig p hp hpV q hq hpq
  by_contra hno
  push Not at hno
  let J : ℝ² := WithLp.toLp 2 ![-(p - q) 1, (p - q) 0]
  let w : ℝ² → ℝ² := fun x => if x = p then J else 0
  have hqp : q ≠ p := by
    intro h; rw [h, dist_self] at hpq; norm_num at hpq
  have hpin : ∀ x ∈ V, w x = 0 := by
    intro x hx
    have hxp : x ≠ p := fun h => hpV (h ▸ hx)
    simp [w, hxp]
  have hinnerJ : ∀ y : ℝ², ⟪p - y, J⟫_ℝ = (p - q) 0 * (p - y) 1 - (p - q) 1 * (p - y) 0 := by
    intro y
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [J, dotProduct, Fin.sum_univ_two]; ring
  have horth : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → ⟪x - y, w x - w y⟫_ℝ = 0 := by
    intro x hx y hy hxy
    by_cases hxp : x = p
    · have hyp : y ≠ p := by
        intro h; rw [hxp, h, dist_self] at hxy; norm_num at hxy
      have hpy : dist p y = 1 := by rw [← hxp]; exact hxy
      simp only [w, hxp, hyp, if_true, if_false, sub_zero]
      rw [hinnerJ]; exact hno y hy hpy
    · by_cases hyp : y = p
      · have hpx : dist p x = 1 := by rw [← hyp, dist_comm]; exact hxy
        simp only [w, hxp, hyp, if_true, if_false, zero_sub]
        rw [inner_neg_right, ← inner_neg_left, neg_sub, hinnerJ]; exact hno x hx hpx
      · simp [w, hxp, hyp]
  have heq := hrig w hpin horth p hp q hq hpq
  simp only [w, if_true, hqp, if_false] at heq
  have h0 := congrArg (fun v : ℝ² => v 0) heq
  have h1 := congrArg (fun v : ℝ² => v 1) heq
  simp [J] at h0 h1
  apply hqp
  ext i; fin_cases i
  · change q 0 = p 0; linarith
  · change q 1 = p 1; linarith
