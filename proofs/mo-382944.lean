import OMAStatements.S_mo_382944
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_382944.main := by
  classical
  intro n Ω A f hA hne hf φ
  have hz (x : EuclideanSpace ℝ (Fin n)) : Metric.infDist x (frontier A) = 0 ↔ x ∈ frontier A := by
    rw [← Metric.mem_closure_iff_infDist_zero hne, isClosed_frontier.closure_eq]
  have habs (x : EuclideanSpace ℝ (Fin n)) : |φ x| = Metric.infDist x (frontier A) := by
    dsimp [φ]
    split_ifs <;> simp [abs_neg, abs_of_nonneg Metric.infDist_nonneg]
  have hzero (x : EuclideanSpace ℝ (Fin n)) : φ x = 0 ↔ x ∈ frontier A := by aesop
  refine ⟨fun x _ => habs x, ?_, ?_⟩
  · simp_all
  · intro x hx
    have hp : 0 < φ x ↔ x ∈ interior A := by
      by_cases ha : x ∈ A
      · have he : 0 < Metric.infDist x (frontier A) ↔ x ∈ interior A := by
          constructor
          · intro h
            by_contra hn
            exact h.ne' ((hz x).mpr ⟨subset_closure ha, hn⟩)
          · intro hi
            grind
        aesop
      · have hi : x ∉ interior A := fun h => ha (interior_subset h)
        simp [φ, ha, hi, not_lt.mpr (neg_nonpos.mpr Metric.infDist_nonneg)]
    constructor
    · grind
    · grind
