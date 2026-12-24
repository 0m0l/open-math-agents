import OMAStatements.S_arxiv_1808_07923
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_07923.main := by
  intro G X Y _ _ _ _ _ _ _ Z e _ _ _ _ _
  constructor
  · intro h C hC ε hε
    have := h C hC (Set.range fun y : Y => Metric.ball y (ε/3))
      (by rintro V ⟨y, rfl⟩; exact Metric.isOpen_ball)
      (Set.eq_univ_of_forall fun y => ⟨Metric.ball y (ε/3), Set.mem_range_self y, Metric.mem_ball_self (by linarith)⟩)
    filter_upwards [this] with g hg
    obtain ⟨V, ⟨y, hy⟩, hV⟩ := hg
    subst hy
    calc Metric.diam (OMA.S_arxiv_1808_07923.translated e C g)
        ≤ Metric.diam (Metric.ball y (ε/3)) := Metric.diam_mono hV Metric.isBounded_ball
      _ ≤ 2 * (ε/3) := Metric.diam_ball (by linarith)
      _ < ε := by linarith
  · intro h C hC U hU hcov
    obtain ⟨δ, hδ, hl⟩ := lebesgue_number_lemma_of_metric (s := (Set.univ : Set Y))
      (c := fun V : U => (V : Set Y)) isCompact_univ (fun V => hU V V.2)
      (by intro y _; have : y ∈ ⋃₀ U := hcov ▸ Set.mem_univ y
          obtain ⟨V, hV, hy⟩ := this
          exact Set.mem_iUnion.2 ⟨⟨V, hV⟩, hy⟩)
    filter_upwards [h C hC δ hδ] with g hg
    by_cases hne : (OMA.S_arxiv_1808_07923.translated e C g).Nonempty
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨V, hV⟩ := hl x (Set.mem_univ _)
      refine ⟨V, V.2, fun y hy => hV ?_⟩
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (Set.subset_univ _)) hy hx) hg
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      obtain ⟨y⟩ := (inferInstance : Nonempty Y)
      have : y ∈ ⋃₀ U := hcov ▸ Set.mem_univ y
      obtain ⟨V, hV, _⟩ := this
      exact ⟨V, hV, by rw [hne]; exact Set.empty_subset _⟩
