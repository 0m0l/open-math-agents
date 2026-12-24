import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R1.H1.R2.H1.R1.H1.R2.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R1.H1.R2.H1.R1.H1.R2.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1
-- Credit: @orangekj
-- Proof: g = dslope f ρ is holomorphic on the closed disc; on the circle |z - ρ| ≥ 1/4 gives
-- |g| ≤ 4 M |f s₀|, the maximum modulus principle carries this inside, and |s₀ - ρ| ≤ 5/4
-- gives 4 M |f s₀| ≤ 5 M |g s₀|.

open Filter Real Complex Metric
open scoped Topology

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f s₀ ρ M hM hdiff hf0 hbd hρ hfρ w hw
  set g : ℂ → ℂ := dslope f ρ with hgdef
  have hρd : dist ρ s₀ ≤ 5 / 4 := Metric.mem_closedBall.mp hρ
  have hρball : ρ ∈ Metric.ball s₀ (3 / 2) := by
    rw [Metric.mem_ball]; linarith
  have hnhds : Metric.closedBall s₀ (3 / 2) ∈ 𝓝 ρ :=
    mem_nhds_iff.2 ⟨Metric.ball s₀ (3 / 2), Metric.ball_subset_closedBall, Metric.isOpen_ball,
      hρball⟩
  have hgdiff : DifferentiableOn ℂ g (Metric.closedBall s₀ (3 / 2)) :=
    (differentiableOn_dslope hnhds).2 hdiff
  have hs₀ρ : s₀ ≠ ρ := fun h => hf0 (h ▸ hfρ)
  have hg_of_ne : ∀ z, z ≠ ρ → g z = f z / (z - ρ) := by
    intro z hz
    rw [hgdef, dslope_of_ne _ hz, slope_def_field, hfρ, sub_zero]
  have hpos : 0 < ‖s₀ - ρ‖ := norm_pos_iff.2 (sub_ne_zero.2 hs₀ρ)
  have hdist : ‖s₀ - ρ‖ ≤ 5 / 4 := by
    rw [← dist_eq_norm, dist_comm]; exact hρd
  have hgs₀ : ‖g s₀‖ = ‖f s₀‖ / ‖s₀ - ρ‖ := by
    rw [hg_of_ne s₀ hs₀ρ, norm_div]
  have hMf : 0 ≤ M * ‖f s₀‖ := mul_nonneg (by linarith) (norm_nonneg _)
  -- On the circle of radius 3/2, |z - ρ| ≥ 1/4, so |g| ≤ 4 M |f s₀|.
  have hC : ∀ z ∈ frontier (Metric.ball s₀ (3 / 2)), ‖g z‖ ≤ 4 * M * ‖f s₀‖ := by
    intro z hz
    rw [frontier_ball s₀ (by norm_num : (3 / 2 : ℝ) ≠ 0)] at hz
    have hzd : dist z s₀ = 3 / 2 := Metric.mem_sphere.mp hz
    have htri := dist_triangle z ρ s₀
    rw [dist_eq_norm z ρ] at htri
    have hzρ : 1 / 4 ≤ ‖z - ρ‖ := by linarith
    have hzne : z ≠ ρ := by
      intro h
      rw [h, sub_self, norm_zero] at hzρ
      norm_num at hzρ
    rw [hg_of_ne z hzne, norm_div, div_le_iff₀ (by linarith)]
    have hfz := hbd z (Metric.sphere_subset_closedBall hz)
    nlinarith
  -- Maximum modulus principle on the disc.
  have hcl : closure (Metric.ball s₀ (3 / 2)) = Metric.closedBall s₀ (3 / 2) :=
    closure_ball s₀ (by norm_num)
  have hdc : DiffContOnCl ℂ g (Metric.ball s₀ (3 / 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [hcl]
    exact hgdiff
  have hmax : ‖g w‖ ≤ 4 * M * ‖f s₀‖ :=
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc hC
      (by rw [hcl]; exact hw)
  have hfin : 4 * M * ‖f s₀‖ ≤ 5 * M * ‖g s₀‖ := by
    rw [hgs₀, mul_div_assoc', le_div_iff₀ hpos]
    nlinarith
  linarith
