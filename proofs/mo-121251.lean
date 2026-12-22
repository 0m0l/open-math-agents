import OMAStatements.S_mo_121251
import Mathlib

namespace OMA.MO121251

open OMA.S_mo_121251

open OMA.S_mo_121251

theorem main' : 
    ∀ (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) (s : ℕ → Set α),
    (∀ n, μ (s n) = 0) → μ (⋃ n, s n) = 0
    := by
  intro α _ μ s h
  exact MeasureTheory.measure_iUnion_null h

end OMA.MO121251

theorem OMA.solution : type_of% @OMA.S_mo_121251.main := by
  exact OMA.MO121251.main'
