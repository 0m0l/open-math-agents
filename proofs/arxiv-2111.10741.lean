import OMAStatements.S_arxiv_2111_10741

open OMA.S_arxiv_2111_10741 Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_10741.main := by
  intro K _ _ _ π hπ hsmall
  haveI : ProperSpace K := .of_locallyCompactSpace K
  have hpos : 0 < ‖π‖ := norm_pos_iff.2 hπ
  have hrpos : ∀ k : ℤ, 0 < ‖π‖ ^ k := fun k => zpow_pos hpos k
  have hsmallpow : ∀ ε : ℝ, 0 < ε → ∃ k : ℤ, ‖π‖ ^ k < ε := by
    intro ε hε
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hsmall
    exact ⟨m, by rw [zpow_natCast]; exact hm⟩
  have hbigpow : ∀ r : ℝ, ∃ k : ℤ, r ≤ ‖π‖ ^ k := by
    intro r
    have h1 : 1 < ‖π‖⁻¹ := (one_lt_inv₀ hpos).2 hsmall
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt r h1
    refine ⟨-(m : ℤ), ?_⟩
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact hm.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Metric.nhds_basis_closedBall.to_hasBasis (fun ε hε => ?_) (fun k _ => ?_)
    · obtain ⟨k, hk⟩ := hsmallpow ε hε
      exact ⟨k, trivial, Metric.closedBall_subset_closedBall hk.le⟩
    · exact ⟨‖π‖ ^ k, hrpos k, le_rfl⟩
  · intro k
    apply Metric.closedBall_subset_closedBall
    rw [zpow_add_one₀ hpos.ne']
    exact mul_le_of_le_one_right (hrpos k).le hsmall.le
  · intro k
    exact ⟨IsUltrametricDist.isOpen_closedBall _ (hrpos k).ne', Metric.isClosed_closedBall,
      isCompact_closedBall _ _⟩
  · rw [eq_univ_iff_forall]
    intro x
    obtain ⟨k, hk⟩ := hbigpow ‖x‖
    exact mem_iUnion.2 ⟨k, by simpa [fractionalBall] using hk⟩
  · ext x
    simp only [mem_iInter, mem_singleton_iff, fractionalBall, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro h
      by_contra hx
      obtain ⟨k, hk⟩ := hsmallpow ‖x‖ (norm_pos_iff.2 hx)
      exact absurd (h k) (not_le.2 hk)
    · rintro rfl k
      simp [(hrpos k).le]
