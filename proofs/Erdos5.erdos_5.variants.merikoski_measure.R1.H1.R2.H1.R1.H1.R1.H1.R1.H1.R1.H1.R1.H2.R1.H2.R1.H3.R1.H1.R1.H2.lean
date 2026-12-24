import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

-- Maximum modulus bound for g = dslope f rho: on the circle of radius 4, |z - rho| >= 2, and
-- |g s0| >= |f s0| / 2 because |s0 - rho| <= 2.

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2

lemma factor' (f : ℂ → ℂ) (ρ : ℂ) (h : f ρ = 0) (z : ℂ) : f z = (z - ρ) * dslope f ρ z := by
  have := sub_smul_dslope f ρ z
  rw [h, sub_zero, smul_eq_mul] at this
  exact this.symm

lemma diff_dslope' (f : ℂ → ℂ) (ρ : ℂ) (hf : Differentiable ℂ f) :
    Differentiable ℂ (dslope f ρ) := by
  intro z
  exact ((Complex.differentiableOn_dslope (s := Set.univ) Filter.univ_mem).mpr
    hf.differentiableOn).differentiableAt Filter.univ_mem

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2

open OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro f s₀ ρ M hf hf0 hbd hρ0 hρ2 z hz
  have hfg := factor' f ρ hρ0
  have hgd := diff_dslope' f ρ hf
  have hs₀f := hfg s₀
  have hn0 : ‖f s₀‖ = ‖s₀ - ρ‖ * ‖dslope f ρ s₀‖ := by rw [hs₀f, norm_mul]
  have hsr : ‖s₀ - ρ‖ ≤ 2 := by rw [norm_sub_rev]; exact hρ2
  have h3 : ‖f s₀‖ ≤ 2 * ‖dslope f ρ s₀‖ := by
    rw [hn0]; exact mul_le_mul_of_nonneg_right hsr (norm_nonneg _)
  have hE := (Real.exp_pos M).le
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball s₀ 4)
    Metric.isBounded_ball hgd.diffContOnCl ?_ ?_
  · rw [frontier_ball s₀ (by norm_num)]
    intro w hw
    rw [mem_sphere_iff_norm] at hw
    have htri := norm_sub_le_norm_sub_add_norm_sub w ρ s₀
    have h2 : 2 ≤ ‖w - ρ‖ := by linarith
    have h1 : ‖w - ρ‖ * ‖dslope f ρ w‖ ≤ Real.exp M * ‖f s₀‖ := by
      rw [← norm_mul, ← hfg w]; exact hbd w hw.le
    nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (dslope f ρ w)),
      mul_le_mul_of_nonneg_left h3 hE]
  · rw [closure_ball s₀ (by norm_num), Metric.mem_closedBall, dist_eq_norm]
    exact hz
