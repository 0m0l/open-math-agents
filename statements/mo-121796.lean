import Mathlib

/-!
# Global uniqueness from local analytic Banach orbit expansions

MathOverflow 121796, the local-to-global step in the question.
https://mathoverflow.net/questions/121796

The question starts with the expansion of each analytic orbit already recovered
from the infinitesimal action near the identity. If two representations have
those same expansions on a dense set of common analytic vectors, they agree
on the entire connected group. The neighborhoods may depend on the vector.
-/

namespace OMA.S_mo_121796

theorem main :
    ∀ {E G V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [Group G] [TopologicalSpace G] [ChartedSpace E G] [ConnectedSpace G]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (ρ σ : G →* (V ≃L[ℝ] V)) (D : Set V),
    Dense D →
    (∀ v ∈ D, ∀ g : G,
      AnalyticOnNhd ℝ (fun z => ρ ((chartAt E g).symm z) v) (chartAt E g).target ∧
      AnalyticOnNhd ℝ (fun z => σ ((chartAt E g).symm z) v) (chartAt E g).target) →
    (∀ v ∈ D, ∃ p : FormalMultilinearSeries ℝ E V,
      HasFPowerSeriesAt (fun z => ρ ((chartAt E (1 : G)).symm z) v) p (chartAt E (1 : G) 1) ∧
      HasFPowerSeriesAt (fun z => σ ((chartAt E (1 : G)).symm z) v) p (chartAt E (1 : G) 1)) →
    ρ = σ := by
  sorry

end OMA.S_mo_121796
