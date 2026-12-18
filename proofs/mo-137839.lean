import OMAStatements.S_mo_137839
import Mathlib
open OMA.S_mo_137839
theorem OMA.solution : type_of% @OMA.S_mo_137839.main := by
  have ht : ∀ x ∈ Set.Ioi (0 : ℝ), tangentConeAt ℝ (Set.Ioi (0 : ℝ)) x = Set.univ := fun x hx => tangentConeAt_of_mem_nhds (isOpen_Ioi.mem_nhds hx)
  have hz : tangent ({0} : Set ℝ) 0 = ⊥ := eq_bot_iff.2 (Submodule.span_le.2 fun v hv => by simpa using tangentConeAt_subset_zero (by rw [accPt_principal_iff_nhdsWithin]; simp) hv)
  refine ⟨_, _, rfl, rfl, Set.Ioi_union_left.symm, by simp, ⟨1, by norm_num⟩, isOpen_Ioi, closure_Ioi 0, isCompact_univ, fun g => ⟨contDiff_id, fun x => by simp, fun x => ⟨.rfl, .rfl⟩⟩, ht, hz, fun x hx => ?_, fun x hx => ?_⟩
  · exact Submodule.eq_top_iff'.2 fun y => Submodule.mem_span_singleton.2 ⟨y / x, by simp [(show (0:ℝ) < x from hx).ne']⟩
  · rw [hz]; unfold tangent; rw [ht x hx, Submodule.span_univ]; simp
