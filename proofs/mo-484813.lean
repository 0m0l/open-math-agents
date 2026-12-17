import OMAStatements.S_mo_484813
import Mathlib.Dynamics.Ergodic.Ergodic

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_484813.main := by
  intro X Y _ _ μ _ T S π hS hπ hcomm
  have hmp : MeasurePreserving T μ μ → MeasurePreserving S (μ.map π) (μ.map π) := by
    intro hT
    refine ⟨hS, ?_⟩
    rw [Measure.map_map hS hπ, ← hcomm, ← Measure.map_map hπ hT.measurable, hT.map_eq]
  refine ⟨fun hT => ⟨Measure.isProbabilityMeasure_map hπ.aemeasurable, hmp hT⟩, ?_⟩
  intro hErg
  refine ⟨hmp hErg.toMeasurePreserving, ⟨fun s hs hSs => ?_⟩⟩
  have hpre_meas : MeasurableSet (π ⁻¹' s) := hπ hs
  have hpre_inv : T ⁻¹' (π ⁻¹' s) = π ⁻¹' s := by
    change (π ∘ T) ⁻¹' s = π ⁻¹' s
    rw [hcomm]
    change π ⁻¹' (S ⁻¹' s) = π ⁻¹' s
    rw [hSs]
  rw [Filter.eventuallyConst_set]
  rcases hErg.ae_empty_or_univ hpre_meas hpre_inv with h0 | h1
  · right
    rw [ae_eq_empty] at h0
    rw [ae_iff]
    simpa [Measure.map_apply hπ hs] using h0
  · left
    rw [ae_eq_univ] at h1
    rw [ae_iff]
    change (μ.map π) sᶜ = 0
    rw [Measure.map_apply hπ hs.compl]
    exact h1
