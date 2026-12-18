import OMAStatements.S_mo_382944
import Mathlib
open Set

theorem OMA.solution : type_of% @OMA.S_mo_382944.main := by
  classical
  intro n Ω A f hA hne hf φ
  have hz x : Metric.infDist x (frontier A) = 0 ↔ x ∈ frontier A := by
    rw [← Metric.mem_closure_iff_infDist_zero hne, isClosed_frontier.closure_eq]
  have habs x : |φ x| = Metric.infDist x (frontier A) := by
    unfold φ; split_ifs <;> simp [abs_of_nonneg Metric.infDist_nonneg]
  have h0 x : φ x = 0 ↔ x ∈ frontier A := by rw [← hz, ← habs, abs_eq_zero]
  refine ⟨fun x _ => habs x, Set.ext fun x => and_congr_right fun _ => h0 x, fun x hx => ?_⟩
  have hp : 0 < φ x ↔ 0 < f x := by
    rw [(hf x hx).1]
    by_cases ha : x ∈ A
    · rw [show φ x = _ from if_pos ha, Metric.infDist_nonneg.lt_iff_ne', Ne, hz, show x ∈ frontier A ↔ x ∈ closure A \ interior A from .rfl]
      simp only [mem_diff, subset_closure ha, true_and, not_not]
    · simp [φ, ha, show x ∉ interior A from fun h => ha (interior_subset h), not_lt.2 Metric.infDist_nonneg]
  have hz' := (h0 x).trans (hf x hx).2.symm
  exact ⟨hp, by rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq, hp, eq_comm, hz', eq_comm]⟩
