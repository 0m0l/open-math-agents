import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Compactness.Paracompact

/-!
# Smoothing atlases and maps on Banach manifolds

Source https://mathoverflow.net/questions/511161
Credit @deepqntm

The post explicitly asks about the Banach case of both smoothing questions.
Manifolds are modeled on real Banach spaces with no boundary and have Hausdorff,
paracompact underlying topology. The model spaces may have infinite dimension.

A compatible $C^\ell$ atlas keeps the underlying topology and makes the
identity between the original and new atlases $C^k$ in both directions.
Uniqueness is up to a $C^\ell$ diffeomorphism. The parameter $\ell$ can be
finite or smooth.

Density is interpreted in the compact-open $C^r$ topology. A neighborhood of
a map is tested on finitely many compact sets in source charts and corresponding
target charts. The approximant must send each compact set into the same target
chart and approximate the coordinate derivatives, including order zero, up to
order $r$ in operator norm. Coordinate jets are taken on the part of the source
chart that maps into the target chart.
-/

namespace OMA.S_mo_511161

open scoped ContDiff Manifold

section Atlases

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]

def IsAtlasUpgrade (old new : ChartedSpace E M) (k l : ℕ∞ω) : Prop :=
  @IsManifold ℝ _ E _ _ E _ (𝓘(ℝ, E)) l M _ new ∧
    @ContMDiff ℝ _ E _ _ E _ (𝓘(ℝ, E)) M _ old E _ _ E _ (𝓘(ℝ, E)) M _ new k id ∧
    @ContMDiff ℝ _ E _ _ E _ (𝓘(ℝ, E)) M _ new E _ _ E _ (𝓘(ℝ, E)) M _ old k id

def UniqueSmootherAtlas (old : ChartedSpace E M) (k l : ℕ∞ω) : Prop :=
  ∃ new : ChartedSpace E M, IsAtlasUpgrade old new k l ∧
    ∀ other : ChartedSpace E M, IsAtlasUpgrade old other k l →
      Nonempty (@Diffeomorph ℝ _ E _ _ E _ _ E _ E _
        (𝓘(ℝ, E)) (𝓘(ℝ, E)) M _ new M _ other l)

end Atlases

section Approximation

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [TopologicalSpace N]

def coordinateDomain (e : OpenPartialHomeomorph M E) (e' : OpenPartialHomeomorph N F)
    (f : M → N) : Set E :=
  e.target ∩ (f ∘ e.symm) ⁻¹' e'.source

noncomputable def coordinateJet (e : OpenPartialHomeomorph M E)
    (e' : OpenPartialHomeomorph N F) (f : M → N) (j : ℕ) (x : E) :
    E [×j]→L[ℝ] F :=
  iteratedFDerivWithin ℝ j (e' ∘ f ∘ e.symm) (coordinateDomain e e' f) x

def ApproximableInCharts [ChartedSpace E M] [ChartedSpace F N]
    (k r : ℕ) (f : M → N) : Prop :=
  ∀ (m : ℕ) (e : Fin m → OpenPartialHomeomorph M E)
    (e' : Fin m → OpenPartialHomeomorph N F) (K : Fin m → Set E),
    (∀ i, e i ∈ atlas E M ∧ e' i ∈ atlas F N ∧
      IsCompact (K i) ∧ K i ⊆ coordinateDomain (e i) (e' i) f) →
    ∀ ε : ℝ, 0 < ε →
      ∃ g : M → N, ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, F)) k g ∧
        ∀ i, K i ⊆ coordinateDomain (e i) (e' i) g ∧
          ∀ x ∈ K i, ∀ j ≤ r,
            ‖coordinateJet (e i) (e' i) f j x - coordinateJet (e i) (e' i) g j x‖ < ε

end Approximation

universe u v w z

theorem main :
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (M : Type v) [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
      [old : ChartedSpace E M] (k : ℕ) [IsManifold (𝓘(ℝ, E)) k M],
      0 < k → ∀ l : ℕ∞ω, (k : ℕ∞ω) < l → l ≤ ∞ → UniqueSmootherAtlas old k l) ∧
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (M : Type v) [TopologicalSpace M] [T2Space M] [ParacompactSpace M] [ChartedSpace E M]
      (N : Type z) [TopologicalSpace N] [T2Space N] [ParacompactSpace N] [ChartedSpace F N]
      (k r : ℕ) [IsManifold (𝓘(ℝ, E)) k M] [IsManifold (𝓘(ℝ, F)) k N],
      r < k → ∀ f : M → N, ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, F)) r f →
        ApproximableInCharts (E := E) (F := F) k r f) := by
  sorry

end OMA.S_mo_511161
