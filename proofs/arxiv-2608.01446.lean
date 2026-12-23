import OMAStatements.S_arxiv_2608_01446
import Mathlib

open Set Metric Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_01446.main := by
  intro G N _ _ π h K hK
  choose e hm he using h.isLocalHomeomorph
  obtain ⟨δ, hd, hδ⟩ := lebesgue_number_lemma_of_metric hK (fun i => (e i).open_source) (by
    intro x hx
    exact mem_iUnion.mpr ⟨x, hm x⟩)
  refine ⟨δ, hd, ?_⟩
  intro g hg r hr
  obtain ⟨i, hi⟩ := hδ g hg
  rw [he i]
  exact (e i).isOpenEmbedding_restrict.isEmbedding.comp (IsEmbedding.inclusion ((ball_subset_ball hr.le).trans hi))
