import OMAReductions.R_arxiv_2302_12224_R1
import Mathlib
open MeasureTheory Filter Topology

theorem OMA.solution : OMA.R_arxiv_2302_12224_R1.H1 := by
  intro V g M hp h0 hs hm ht i
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let a := ε / (2*M)
  have ha : 0 < a := by unfold a; positivity
  have he : a*M = ε/2 := by unfold a; field_simp
  let r (j : ℕ) (z : V) := max 0 (g i z * g j z - a * g j z ^ 2)
  have hdom (j : ℕ) (z : V) : ‖r j z‖ ≤ (g i z ^ 2) / a := by
    rw [Real.norm_of_nonneg (show 0 ≤ r j z from le_max_left _ _)]
    refine max_le (by positivity) ((le_div_iff₀ ha).mpr ?_)
    nlinarith only [sq_nonneg (g i z - a*g j z),sq_nonneg (g i z),sq_nonneg (a*g j z)]
  have hs' := (hs i).div_const a
  have decay : Tendsto (fun j => ∑' z, r j z) atTop (𝓝 0) := by
    have hlim (z : V) : Tendsto (fun j => r j z) atTop (𝓝 (0:ℝ)) := by
      simpa [r] using (tendsto_const_nhds (x := (0:ℝ))).max
        (((ht z).const_mul (g i z)).sub (((ht z).pow 2).const_mul a))
    simpa using tendsto_tsum_of_dominated_convergence (f := r) (g := fun _ => 0)
      hs' hlim (Eventually.of_forall hdom)
  filter_upwards [decay.eventually (gt_mem_nhds (half_pos hε))] with j hj
  have hr : Summable (r j) := Summable.of_norm_bounded hs' (hdom j)
  have hu := hr.add ((hs j).mul_left a)
  have hle (z : V) : g i z * g j z ≤ r j z + a*g j z ^ 2 :=
    sub_le_iff_le_add.mp (le_max_right _ _)
  have nn (z : V) := mul_nonneg (h0 i z) (h0 j z)
  have hf := Summable.of_nonneg_of_le nn hle hu
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (tsum_nonneg nn)]
  refine lt_of_le_of_lt (hf.tsum_le_tsum hle hu) ?_
  rw [hr.tsum_add ((hs j).mul_left a), tsum_mul_left]
  change (∑' z, r j z) < ε/2 at hj
  linarith only [hj,he,mul_le_mul_of_nonneg_left (hm j) ha.le]
