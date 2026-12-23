import OMAStatements.S_mo_509695
import Mathlib

open OMA.S_mo_509695 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_509695.main := by
  refine ⟨⟨id, differentiable_id⟩, ⟨fun _ => 0, differentiable_const 0⟩,
    fun _ => ⟨rfl, rfl⟩, ?_, ⟨fun _ => 0, analyticAt_const, EventuallyEq.rfl⟩⟩
  rintro ⟨g, hg, heq⟩
  -- An extension would make t * g(t) continuous at zero with value zero.
  have hlim : Tendsto (fun t => t * g t) (𝓝[≠] (0 : ℂ)) (𝓝 (0 * g 0)) :=
    (continuousAt_id.mul hg.continuousAt).continuousWithinAt
  have hone : (fun t => t * g t) =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => 1 := by
    filter_upwards [heq, self_mem_nhdsWithin] with t ht hne
    change t⁻¹ = g t at ht
    exact (congrArg (t * ·) ht.symm).trans (mul_inv_cancel₀ hne)
  have h := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hone.symm)
  simp at h
