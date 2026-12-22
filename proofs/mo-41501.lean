import OMAStatements.S_mo_41501
import Mathlib

namespace OMA.MO41501

open OMA.S_mo_41501

open OMA.S_mo_41501

theorem main' : 
    ∀ (X : Type) [MetricSpace X] (s t u : Set X),
    0 ≤ Metric.hausdorffDist s t ∧ Metric.hausdorffDist s t = Metric.hausdorffDist t s ∧
      (Metric.hausdorffEDist s u ≠ ⊤ → Metric.hausdorffEDist u t ≠ ⊤ →
        Metric.hausdorffDist s t ≤ Metric.hausdorffDist s u + Metric.hausdorffDist u t)
    := by
  intro X _ s t u
  exact ⟨Metric.hausdorffDist_nonneg, Metric.hausdorffDist_comm, fun h1 _ => Metric.hausdorffDist_triangle h1⟩

end OMA.MO41501

theorem OMA.solution : type_of% @OMA.S_mo_41501.main := by
  exact OMA.MO41501.main'
