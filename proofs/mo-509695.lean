import OMAStatements.S_mo_509695

namespace OMA.P_mo_509695

open Filter
open scoped Topology

private theorem reciprocal_has_no_analytic_extension :
    ¬ ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ (fun t : ℂ => t⁻¹) =ᶠ[𝓝[≠] 0] g := by
  rintro ⟨g, hg, heq⟩
  have hnonzero : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), t ≠ 0 := by
    simpa using (eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ))
  have hproduct : (fun _ : ℂ => (1 : ℂ)) =ᶠ[𝓝[≠] 0] (fun t => t * g t) := by
    filter_upwards [heq, hnonzero] with t ht ht₀
    change t⁻¹ = g t at ht
    rw [← ht, mul_inv_cancel₀ ht₀]
  have hcont : ContinuousAt (fun t : ℂ => t * g t) 0 :=
    continuousAt_id.mul hg.continuousAt
  have hzero : Tendsto (fun t : ℂ => t * g t) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_mul] using hcont.continuousWithinAt.tendsto
  exact zero_ne_one (tendsto_nhds_unique hzero (tendsto_const_nhds.congr' hproduct))

end OMA.P_mo_509695

open OMA.S_mo_509695 OMA.P_mo_509695

theorem OMA.solution : type_of% @OMA.S_mo_509695.main := by
  refine ⟨⟨id, differentiable_id⟩, ⟨fun _ => 0, differentiable_const 0⟩, ?_, ?_, ?_⟩
  · intro z
    exact ⟨rfl, rfl⟩
  · exact reciprocal_has_no_analytic_extension
  · exact ⟨fun _ => 0, analyticAt_const, Filter.EventuallyEq.rfl⟩
