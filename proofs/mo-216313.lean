import OMAStatements.S_mo_216313
import Mathlib

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_216313.main := by
  intro Ω E _ μ _ _ _ _ _ u Sol hmeas hcpt hsol huniq
  have hconv : ∀ᵐ w ∂μ, ∃ x, Sol w x ∧ Tendsto (fun n => u n w) atTop (𝓝 x) := by
    filter_upwards [hcpt, hsol, huniq] with w h1 h2 h3
    obtain ⟨r, hr, x, hx⟩ := h1 id strictMono_id
    have hSx : Sol w x := h2 (id ∘ r) x hr hx
    refine ⟨x, hSx, ?_⟩
    apply Filter.tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨φ, -, hφ⟩ := Filter.strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨r', hr', y, hy⟩ := h1 (ns ∘ φ) hφ
    have hSy : Sol w y := h2 ((ns ∘ φ) ∘ r') y (hφ.comp hr') hy
    have := h3 x y hSx hSy
    subst this
    exact ⟨φ ∘ r', hy⟩
  obtain ⟨U, hU, hUt⟩ := measurable_limit_of_tendsto_metrizable_ae (μ := μ) (L := atTop)
    (fun n => (hmeas n).aemeasurable) (hconv.mono fun w ⟨x, _, hx⟩ => ⟨x, hx⟩)
  refine ⟨U, hU.aemeasurable, ?_⟩
  filter_upwards [hconv, hUt] with w ⟨x, hSx, hx⟩ hU2
  have := tendsto_nhds_unique hx hU2
  subst this
  exact ⟨hSx, hU2⟩
