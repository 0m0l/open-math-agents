import OMAStatements.S_arxiv_2111_10741
import Mathlib
open OMA.S_arxiv_2111_10741 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_10741.main := by
  intro K _ _ _ π hπ hsmall
  have hr0 : 0 < ‖π‖ := norm_pos_iff.2 hπ
  haveI : ProperSpace K := ProperSpace.of_locallyCompactSpace K
  have hpos : ∀ k : ℤ, 0 < ‖π‖ ^ k := fun k => zpow_pos hr0 k
  have hsmallk : ∀ ε : ℝ, 0 < ε → ∃ k : ℤ, ‖π‖ ^ k ≤ ε := by
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hsmall
    exact ⟨n, by rw [zpow_natCast]; exact hn.le⟩
  have hbigk : ∀ M : ℝ, ∃ k : ℤ, M ≤ ‖π‖ ^ k := by
    intro M
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (one_lt_inv_iff₀.2 ⟨hr0, hsmall⟩)
    refine ⟨-(n : ℤ), ?_⟩
    rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hn.le
  have hanti : ∀ k : ℤ, ‖π‖ ^ (k + 1) ≤ ‖π‖ ^ k := by
    intro k
    rw [zpow_add_one₀ hr0.ne']
    exact mul_le_of_le_one_right (hpos k).le hsmall.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Metric.nhds_basis_closedBall.to_hasBasis
      (fun ε hε => by
        obtain ⟨k, hk⟩ := hsmallk ε hε
        exact ⟨k, trivial, Metric.closedBall_subset_closedBall hk⟩)
      (fun k _ => ⟨‖π‖ ^ k, hpos k, subset_rfl⟩)
  · intro k
    exact Metric.closedBall_subset_closedBall (hanti k)
  · intro k
    exact ⟨IsUltrametricDist.isOpen_closedBall _ (hpos k).ne', Metric.isClosed_closedBall,
      isCompact_closedBall _ _⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨k, hk⟩ := hbigk ‖x‖
    exact ⟨k, by unfold fractionalBall; rw [mem_closedBall_zero_iff]; exact hk⟩
  · ext x
    simp only [Set.mem_iInter, Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hx
      have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
      obtain ⟨k, hk⟩ := hsmallk (‖x‖ / 2) (by positivity)
      have := h k
      unfold fractionalBall at this
      rw [mem_closedBall_zero_iff] at this
      linarith
    · rintro rfl k
      exact Metric.mem_closedBall_self (hpos k).le
