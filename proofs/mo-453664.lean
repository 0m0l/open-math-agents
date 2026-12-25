import OMAStatements.S_mo_453664
import Mathlib

-- Problem: mo-453664
-- Upstream: https://mathoverflow.net/questions/453664
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory ProbabilityTheory Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453664.main) := by
  rintro ⟨R, hR, h⟩
  let t := R + 1
  have ht : 0 < t := by unfold t; linarith
  let μ := gaussianReal 0 (Real.toNNReal t)
  let s := Set.Ioi (t + 1)
  have hs : μ s ≠ 0 := by
    intro hz
    have hv : Real.toNNReal t ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
    have hz' := gaussianReal_absolutelyContinuous' 0 hv hz
    have hpos : 0 < volume s := isOpen_Ioi.measure_pos volume Set.nonempty_Ioi
    exact hpos.ne' hz'
  have hp : 0 < ((μ.prod μ) (s ×ˢ s)).toReal := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    rw [Measure.prod_prod]
    exact mul_ne_zero hs hs
  let f := fun d : ℝ =>
    (2 * Real.pi) ^ (-(1 : ℝ)) * (t * t) ^ (-(1 / 2 : ℝ)) *
      (t / t)⁻¹ * (d / t) *
      Real.exp (-(1 / 2 : ℝ) * (t ^ 2 / t + d ^ 2 / t))
  have hc : Continuous f := by unfold f; fun_prop (disch := positivity)
  have hl : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa only [ContinuousWithinAt, show f 0 = 0 by simp [f]] using
      (hc.continuousAt.continuousWithinAt : ContinuousWithinAt f (Set.Ioi 0) 0)
  apply hp.not_ge
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with d hd hd'
  change 0 < d at hd
  change d < 1 at hd'
  have hRt : R < t := by unfold t; linarith
  have b := h t (t + t) t (t + d) hRt (by linarith) hRt (by linarith)
  rw [add_sub_cancel_left, add_sub_cancel_left, mul_inv, inv_div t d, ← mul_assoc] at b
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)) b
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  change t + 1 < x at hx
  change t + 1 < y at hy
  exact ⟨by dsimp; linarith, by dsimp; linarith⟩
