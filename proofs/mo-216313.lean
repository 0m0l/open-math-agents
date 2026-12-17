import OMAStatements.S_mo_216313
import Mathlib

open Filter Topology MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_216313.main := by
  intro Ω E _ μ _ _ _ _ _ u Sol hu h1 h2 h3
  classical
  have key : ∀ᵐ w ∂μ, ∃ x, Sol w x ∧ Tendsto (fun n => u n w) atTop (𝓝 x) := by
    filter_upwards [h1, h2, h3] with w hw1 hw2 hw3
    obtain ⟨r, hr, x, hx⟩ := hw1 id strictMono_id
    have hSx : Sol w x := hw2 r x hr hx
    refine ⟨x, hSx, ?_⟩
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨φ, hφ, hnφ⟩ := Filter.strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨r', hr', y, hy⟩ := hw1 (ns ∘ φ) hnφ
    have hSy : Sol w y := hw2 ((ns ∘ φ) ∘ r') y (hnφ.comp hr') hy
    have hxy : y = x := hw3 y x hSy hSx
    refine ⟨φ ∘ r', ?_⟩
    rw [← hxy]
    exact hy
  refine ⟨fun w => if h : ∃ x, Sol w x ∧ Tendsto (fun n => u n w) atTop (𝓝 x)
    then h.choose else Classical.arbitrary E, ?_, ?_⟩
  · refine aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hu n).aemeasurable) ?_
    filter_upwards [key] with w hw
    simp only [dif_pos hw]
    exact hw.choose_spec.2
  · filter_upwards [key] with w hw
    simp only [dif_pos hw]
    exact hw.choose_spec
