import OMAReductions.R_aist_compact_4d_shrinking_ricci_solitons_R1

/-!
Splits `aist-compact-4d-shrinking-ricci-solitons.R1.H2` (non-trivial compact four-dimensional
gradient shrinking Ricci solitons) via Chen's scalar-curvature positivity principle:
- `H1`: every non-trivial compact 4D gradient shrinking Ricci soliton has strictly positive
  scalar curvature everywhere (`0 < ∑ j k, g^{jk} Ric_{jk}`).
- `H2`: every non-trivial compact 4D gradient shrinking Ricci soliton with strictly positive
  scalar curvature everywhere is Kähler.
-/

open Bundle Matrix OMA.S_aist_compact_4d_shrinking_ricci_solitons
open scoped Bundle ContDiff Manifold

namespace OMA.R_aist_compact_4d_shrinking_ricci_solitons_R1_H2_R1

/-- Strict positivity of scalar curvature everywhere on a non-trivial compact 4D gradient
shrinking Ricci soliton. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace Model4 M] [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, Model4)) ∞ Model4
      (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    (f : M → ℝ) (lam : ℝ),
    IsGradientShrinkingRicciSoliton M f lam →
    (∃ p_min p_max : M,
      (∀ q : M, f p_min ≤ f q) ∧
      (∀ q : M, f q ≤ f p_max) ∧
      f p_min < f p_max) →
    (∃ p_pos : M,
      let y := extChartAt (𝓘(ℝ, Model4)) p_pos p_pos
      4 * lam < ∑ j : Fin 4, ∑ k : Fin 4,
        invMetricInChart M p_pos y j k * ricciInChart M p_pos j k y) →
    ∀ p : M,
      let y := extChartAt (𝓘(ℝ, Model4)) p p
      0 < ∑ j : Fin 4, ∑ k : Fin 4,
        invMetricInChart M p y j k * ricciInChart M p j k y

/-- Every non-trivial compact 4D gradient shrinking Ricci soliton with strictly positive scalar
curvature everywhere is Kähler. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace Model4 M] [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, Model4)) ∞ Model4
      (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    (f : M → ℝ) (lam : ℝ),
    IsGradientShrinkingRicciSoliton M f lam →
    (∃ p_min p_max : M,
      (∀ q : M, f p_min ≤ f q) ∧
      (∀ q : M, f q ≤ f p_max) ∧
      f p_min < f p_max) →
    (∃ p_pos : M,
      let y := extChartAt (𝓘(ℝ, Model4)) p_pos p_pos
      4 * lam < ∑ j : Fin 4, ∑ k : Fin 4,
        invMetricInChart M p_pos y j k * ricciInChart M p_pos j k y) →
    (∀ p : M,
      let y := extChartAt (𝓘(ℝ, Model4)) p p
      0 < ∑ j : Fin 4, ∑ k : Fin 4,
        invMetricInChart M p y j k * ricciInChart M p j k y) →
    IsKahler M

theorem main : H1 → H2 → OMA.R_aist_compact_4d_shrinking_ricci_solitons_R1.H2 := by
  intro h1 h2 M _ _ _ _ _ _ _ _ _ f lam hsol hnonconst hsuper
  exact h2 M f lam hsol hnonconst hsuper (h1 M f lam hsol hnonconst hsuper)

end OMA.R_aist_compact_4d_shrinking_ricci_solitons_R1_H2_R1
