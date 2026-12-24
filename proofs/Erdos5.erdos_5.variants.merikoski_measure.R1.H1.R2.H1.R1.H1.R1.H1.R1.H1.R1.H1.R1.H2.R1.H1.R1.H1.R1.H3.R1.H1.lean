import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

-- Jensen zero count: Mathlib AnalyticOnNhd.sum_divisor_le applied to f / f(s0)
-- on radii 5/2 and 29/10 (inside the disc of radius 3 where f is analytic).

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1
end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1

open Filter Real Finset Function

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1
  have hlog : 0 < Real.log ((29 / 10 : ℝ) / (5 / 2)) := Real.log_pos (by norm_num)
  refine ⟨1 / Real.log ((29 / 10 : ℝ) / (5 / 2)), by positivity, ?_⟩
  intro f s₀ M hM hf hfs hb Z hZ hc
  set a : ℂ := (f s₀)⁻¹ with ha
  set g : ℂ → ℂ := fun z => a * f z with hg
  have hfa : AnalyticOnNhd ℂ f (Metric.ball s₀ 3) :=
    (hf.mono Metric.ball_subset_closedBall).analyticOnNhd Metric.isOpen_ball
  have hab : |(29 / 10 : ℝ)| = 29 / 10 := abs_of_pos (by norm_num)
  have hrb : |(5 / 2 : ℝ)| = 5 / 2 := abs_of_pos (by norm_num)
  have hga : AnalyticOnNhd ℂ g (Metric.closedBall s₀ |(29 / 10 : ℝ)|) := by
    intro z hz
    rw [hab, Metric.mem_closedBall] at hz
    exact analyticAt_const.mul (hfa z (by rw [Metric.mem_ball]; linarith))
  have hg1 : g s₀ = 1 := inv_mul_cancel₀ hfs
  have hgc : g s₀ ≠ 0 := by rw [hg1]; exact one_ne_zero
  have hgb : ∀ z ∈ Metric.sphere s₀ |(29 / 10 : ℝ)|, ‖g z‖ ≤ M := by
    intro z hz
    rw [hab, mem_sphere_iff_norm] at hz
    have hz3 : z ∈ Metric.closedBall s₀ 3 := by
      rw [Metric.mem_closedBall, dist_eq_norm, hz]; norm_num
    have h := hb z hz3
    have hpos : 0 < ‖f s₀‖ := norm_pos_iff.mpr hfs
    simp only [hg, ha, norm_mul, norm_inv]
    rw [inv_mul_le_iff₀ hpos]
    linarith [mul_comm M ‖f s₀‖]
  have J := hga.sum_divisor_le (r := 5 / 2) (by rw [hrb]; norm_num) (by rw [hrb, hab]; norm_num)
    hM hgc hgb
  rw [hg1, norm_one, div_one, hrb] at J
  set D := MeromorphicOn.divisor g (Metric.closedBall s₀ (5 / 2)) with hD
  have hgaU : AnalyticOnNhd ℂ g (Metric.closedBall s₀ (5 / 2)) :=
    hga.mono (Metric.closedBall_subset_closedBall (by rw [hab]; norm_num))
  have hcount : ∀ u ∈ Z.toFinset, ((Z.count u : ℕ) : ℤ) ≤ D u := by
    intro u hu
    have huU : u ∈ Metric.closedBall s₀ (5 / 2) := hZ u (Multiset.mem_toFinset.mp hu)
    have hfu : AnalyticAt ℂ f u := hfa u (by
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at huU; linarith)
    have hord : analyticOrderAt g u = analyticOrderAt f u := by
      change analyticOrderAt ((fun _ : ℂ => a) • f) u = _
      rw [analyticOrderAt_smul analyticAt_const hfu]
      rw [(analyticAt_const (v := a)).analyticOrderAt_eq_zero.mpr (by simp [ha, hfs]), zero_add]
    have hne : analyticOrderAt g u ≠ ⊤ :=
      AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hgaU (convex_closedBall _ _).isPreconnected
        (Metric.mem_closedBall_self (by norm_num)) huU
        (by rw [(hgaU s₀ (Metric.mem_closedBall_self (by norm_num))).analyticOrderAt_eq_zero.mpr hgc];
            exact ENat.zero_ne_top)
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hgaU huU]
    have hc' := hc u
    rw [← hord] at hc'
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hn] at hc' ⊢
    simp only [ENat.map_coe, WithTop.untop₀_coe]
    exact_mod_cast hc'
  have hfin := D.finiteSupport (isCompact_closedBall s₀ (5 / 2))
  have hnn : ∀ u, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hgaU u
  have hsum : ((Z.card : ℕ) : ℤ) ≤ ∑ᶠ u, D u := by
    rw [← Multiset.toFinset_sum_count_eq, finsum_eq_sum_of_support_subset (s := Z.toFinset ∪ hfin.toFinset)]
    · push_cast
      refine le_trans (Finset.sum_le_sum hcount) ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun u _ _ => hnn u)
    · intro u hu
      simp only [Finset.coe_union, Set.mem_union, Set.Finite.coe_toFinset]
      exact Or.inr hu
  have hR : ((Z.card : ℕ) : ℝ) ≤ ((∑ᶠ u, D u : ℤ) : ℝ) := by exact_mod_cast hsum
  have hlM := Real.log_nonneg hM
  calc (Z.card : ℝ) ≤ _ := hR
    _ ≤ Real.log M / Real.log ((29 / 10 : ℝ) / (5 / 2)) := J
    _ = 1 / Real.log ((29 / 10 : ℝ) / (5 / 2)) * Real.log M := by ring
    _ ≤ _ := le_add_of_nonneg_right (by positivity)
