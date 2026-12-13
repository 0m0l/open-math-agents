import Mathlib

/-!
# Palis's global conjecture for flows

This states the two assertions quoted in the MathOverflow question, in the
continuous-time setting requested there. For each finite order r ≥ 1 and
each compact connected smooth manifold without boundary, vector fields
whose flows have a finite collection of transitive attractors with
full-volume union of basins are dense in the Cʳ topology. Each attractor
carries an invariant probability measure whose time averages describe
a positive-volume set of points in its basin.

The Cʳ topology is tested by finitely many compact subsets of coordinate
charts and uniform bounds on coordinate derivatives through order r.
The reference volume is specified by its null sets in local coordinates,
which agree with those of any smooth positive volume density.

Source: https://mathoverflow.net/questions/459820
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_459820

open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

abbrev Model (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (Model d) M]

/-- Components of a vector field in the chart centered at c. -/
noncomputable def chartField (V : (x : M) → TangentSpace (𝓘(ℝ, Model d)) x)
    (c : M) (y : Model d) : Model d :=
  let e := extChartAt (𝓘(ℝ, Model d)) c
  let x := e.symm y
  mfderiv (𝓘(ℝ, Model d)) (𝓘(ℝ, Model d)) e x (V x)

/-- Points whose forward trajectories approach A. -/
def basin (φ : ℝ → M → M) (A : Set M) : Set M :=
  {x | Tendsto (fun t ↦ Metric.infDist (φ t x) A) atTop (𝓝 0)}

/-- A physical probability measure carried by an attractor. -/
def HasPhysicalMeasure [MeasurableSpace M] (μ : Measure M)
    (φ : ℝ → M → M) (A : Set M) : Prop :=
  ∃ ν : Measure M, IsProbabilityMeasure ν ∧ ν Aᶜ = 0 ∧
    (∀ t : ℝ, Measure.map (φ t) ν = ν) ∧
    0 < μ {x | x ∈ basin φ A ∧
      ∀ f : C(M, ℝ),
        Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, f (φ t x)) / T)
          atTop (𝓝 (∫ y, f y ∂ν))}

/-- The attractors are compact invariant sets with a dense forward orbit and
a positive-volume basin. -/
def HasFullVolumeBasins [MeasurableSpace M] (μ : Measure M) (φ : ℝ → M → M) : Prop :=
  ∃ (k : ℕ) (A : Fin k → Set M),
    (∀ i, IsCompact (A i) ∧ (∀ t : ℝ, φ t '' A i = A i) ∧
      (∃ x ∈ A i, closure ((fun t : ℝ ↦ φ t x) '' Ici 0) = A i) ∧
      0 < μ (basin φ (A i)) ∧ HasPhysicalMeasure μ φ (A i)) ∧
    (∀ᵐ x ∂μ, ∃ i, x ∈ basin φ (A i))

theorem main :
    ∀ (d : ℕ) (M : Type*) [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (Model d) M] [IsManifold (𝓘(ℝ, Model d)) ∞ M]
      [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ],
      (∀ s : Set M, MeasurableSet s → (μ s = 0 ↔
        ∀ c : M, volume (extChartAt (𝓘(ℝ, Model d)) c ''
          (s ∩ (extChartAt (𝓘(ℝ, Model d)) c).source)) = 0)) →
      ∀ (r : ℕ), 1 ≤ r →
        ∀ (V : (x : M) → TangentSpace (𝓘(ℝ, Model d)) x),
          ContMDiff (𝓘(ℝ, Model d)) ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) r
            (fun x ↦ (⟨x, V x⟩ : TangentBundle (𝓘(ℝ, Model d)) M)) →
          ∀ (m : ℕ) (c : Fin m → M) (K : Fin m → Set (Model d)),
            (∀ i, IsCompact (K i) ∧ K i ⊆ (extChartAt (𝓘(ℝ, Model d)) (c i)).target) →
            ∀ ε : ℝ, 0 < ε →
              ∃ (W : (x : M) → TangentSpace (𝓘(ℝ, Model d)) x) (φ : ℝ → M → M),
                ContMDiff (𝓘(ℝ, Model d)) ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) r
                  (fun x ↦ (⟨x, W x⟩ : TangentBundle (𝓘(ℝ, Model d)) M)) ∧
                (∀ (i : Fin m) (j : ℕ), j ≤ r → ∀ y ∈ K i,
                  ‖iteratedFDeriv ℝ j (chartField W (c i)) y -
                    iteratedFDeriv ℝ j (chartField V (c i)) y‖ < ε) ∧
                Continuous (Function.uncurry φ) ∧
                (∀ x, φ 0 x = x ∧ IsMIntegralCurve (I := 𝓘(ℝ, Model d))
                  (fun t ↦ φ t x) W) ∧
                (∀ s t x, φ (s + t) x = φ s (φ t x)) ∧ HasFullVolumeBasins μ φ := by
  sorry

end OMA.S_mo_459820
