import OMAStatements.S_arxiv_2608_01446
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_01446.main := by
  intro G N _ _ π hπ K hK
  choose e he hfe using fun x => hπ.isLocalHomeomorph x
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun x => (e x).source) (fun x => (e x).open_source)
    (fun y _ => Set.mem_iUnion.2 ⟨y, he y⟩)
  refine ⟨δ, hδ, fun g hg r hr => ?_⟩
  obtain ⟨x, hx⟩ := hball g hg
  have hsub : Metric.ball g r ⊆ (e x).source :=
    (Metric.ball_subset_ball hr.le).trans hx
  have : (Metric.ball g r).domRestrict π = (e x).source.domRestrict (e x) ∘ Set.inclusion hsub := by
    funext y
    simp [Set.domRestrict, hfe x]
  rw [this]
  exact (e x).isEmbedding_restrict.comp (.inclusion hsub)
