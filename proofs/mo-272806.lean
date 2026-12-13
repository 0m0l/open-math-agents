import OMAStatements.S_mo_272806
import Mathlib

open MeasureTheory ProbabilityTheory unitInterval in
theorem OMA.solution : type_of% @OMA.S_mo_272806.main := by
  intro V _ H p
  classical
  have hφ : Measurable (fun S : Set (Sym2 V) => H ⊔ SimpleGraph.fromEdgeSet S) := by
    exact measurable_of_countable _
  have hg : Measurable (fun G : SimpleGraph V => G.edgeSet \ H.edgeSet) := by
    exact (measurable_of_countable (fun s : Set (Sym2 V) => s \ H.edgeSet)).comp
      SimpleGraph.measurable_edgeSet
  have hm : MeasurableSet {G : SimpleGraph V | H ≤ G} := by
    have : {G : SimpleGraph V | H ≤ G} =
        SimpleGraph.edgeSet ⁻¹' {s : Set (Sym2 V) | H.edgeSet ⊆ s} := by
      ext G; simp
    rw [this]
    exact SimpleGraph.measurable_edgeSet (Set.toFinite _).measurableSet
  refine ⟨(setBernoulli (Sym2.diagSetᶜ \ H.edgeSet) p).map
    (fun S : Set (Sym2 V) => H ⊔ SimpleGraph.fromEdgeSet S), ?_, ?_, ?_⟩
  · exact Measure.isProbabilityMeasure_map hφ.aemeasurable
  · rw [ae_map_iff hφ.aemeasurable hm]
    exact ae_of_all _ fun S => le_sup_left
  · rw [Measure.map_map hg hφ]
    conv_rhs => rw [← Measure.map_id (μ := setBernoulli (Sym2.diagSetᶜ \ H.edgeSet) p)]
    apply Measure.map_congr
    filter_upwards [setBernoulli_ae_subset] with S hS
    simp only [Function.comp_apply, id, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    constructor
    · rintro ⟨h1 | ⟨h2, _⟩, h3⟩
      · exact absurd h1 h3
      · exact h2
    · intro he
      exact ⟨Or.inr ⟨he, (hS he).1⟩, (hS he).2⟩
