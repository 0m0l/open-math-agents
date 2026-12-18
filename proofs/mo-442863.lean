import OMAStatements.S_mo_442863
import Mathlib

-- Problem: mo-442863
-- Upstream: https://mathoverflow.net/questions/442863
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_442863.main := by
  intro n μ ν₁ ν₂ h₁ h₂ hdiv πs π hd hc hu
  have near := Metric.tendstoUniformly_iff.mp hu 1 zero_lt_one
  obtain ⟨m, hm⟩ := near.exists
  have conv (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν] :
      Tendsto (fun k => ∫ x, πs k x ∂ν) atTop (𝓝 (∫ x, π x ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖πs m x‖ + 2)
    · exact Eventually.of_forall fun k => (hd k).continuous.aestronglyMeasurable
    · filter_upwards [near] with k hk
      apply ae_of_all
      intro x
      have h := dist_triangle (πs k x) (π x) (πs m x)
      rw [dist_comm (πs k x) (π x)] at h
      linarith [hk x, hm x, norm_sub_norm_le (πs k x) (πs m x),
        dist_eq_norm (πs k x) (πs m x)]
    · exact ((hd m).continuous.integrable_of_hasCompactSupport (hc m)).norm.add
        (integrable_const _)
    · exact ae_of_all _ fun x => hu.tendsto_at x
  simp_rw [fun k => hdiv (πs k) (hd k) (hc k)]
  exact (conv ν₁).sub (conv ν₂)
