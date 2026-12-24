import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Convergence of diffeomorphisms

Source: https://mathoverflow.net/questions/461467/convergence-of-diffeomorphisms
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

The main question allows positive conformal factors multiplying the
pullbacks of the fixed target metric. The subsequence can be postcomposed
with conformal automorphisms of that target metric. Smooth convergence is
the compact-open convergence of every coordinate derivative.
-/

namespace OMA.S_mo_461467

open Bundle Filter Manifold Set
open scoped ContDiff Manifold

universe u

noncomputable section

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M]

abbrev SmoothMetric (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M] :=
  ContMDiffRiemannianMetric (𝓡 n) ∞ (Coordinates n) (TangentSpace (𝓡 n) (M := M))

abbrev SmoothDiffeomorphism (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] :=
  Diffeomorph (𝓡 n) (𝓡 n) M M ∞

/-- Metric coefficients in the chart at `p`. -/
def metricCoefficient (g : SmoothMetric n M) (p : M) (i j : Fin n)
    (z : Coordinates n) : ℝ :=
  let χ := (chartAt (Coordinates n) p).symm
  let D := mfderiv (𝓡 n) (𝓡 n) χ z
  g.inner (χ z) (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))

def MetricsConvergeSmoothly (gSeq : ℕ → SmoothMetric n M) (g : SmoothMetric n M) : Prop :=
  ∀ (p : M) (i j : Fin n) (k : ℕ) (K : Set (Coordinates n)),
    IsCompact K → K ⊆ (chartAt (Coordinates n) p).target →
      TendstoUniformlyOn
        (fun m => iteratedFDeriv ℝ k (metricCoefficient (gSeq m) p i j))
        (iteratedFDeriv ℝ k (metricCoefficient g p i j)) atTop K

/-- Smooth convergence in source and target charts, on compact sets whose
images under the limit lie in the chosen target chart. -/
def MapsConvergeSmoothly (fSeq : ℕ → M → M) (f : M → M) : Prop :=
  ∀ (p q : M) (K : Set (Coordinates n)),
    let χ := chartAt (Coordinates n) p
    let ψ := chartAt (Coordinates n) q
    IsCompact K → K ⊆ χ.target → MapsTo (f ∘ χ.symm) K ψ.source →
      (∀ᶠ m in atTop, MapsTo (fSeq m ∘ χ.symm) K ψ.source) ∧
      ∀ k : ℕ, TendstoUniformlyOn
        (fun m => iteratedFDeriv ℝ k (ψ ∘ fSeq m ∘ χ.symm))
        (iteratedFDeriv ℝ k (ψ ∘ f ∘ χ.symm)) atTop K

def IsRescaledPullback (g h : SmoothMetric n M) (F : SmoothDiffeomorphism n M)
    (u : M → ℝ) : Prop :=
  ∀ (x : M) (v w : TangentSpace (𝓡 n) x),
    let D := mfderiv (𝓡 n) (𝓡 n) F x
    h.inner x v w = u x ^ 2 * g.inner (F x) (D v) (D w)

def IsConformalSelfMap (g : SmoothMetric n M) (F : SmoothDiffeomorphism n M) : Prop :=
  ∃ v : M → ℝ, (∀ x, 0 < v x) ∧ IsRescaledPullback g g F v

theorem main :
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
      (g γ : SmoothMetric n M) (γSeq : ℕ → SmoothMetric n M)
      (F : ℕ → SmoothDiffeomorphism n M) (u : ℕ → M → ℝ),
      (∀ i x, 0 < u i x) →
      (∀ i, IsRescaledPullback g (γSeq i) (F i) (u i)) →
      MetricsConvergeSmoothly γSeq γ →
      ∃ (subseq : ℕ → ℕ) (C : ℕ → SmoothDiffeomorphism n M)
          (limitMap : SmoothDiffeomorphism n M),
        StrictMono subseq ∧
        (∀ i, IsConformalSelfMap g (C i)) ∧
        MapsConvergeSmoothly (n := n) (fun i x => C i (F (subseq i) x)) limitMap := by
  sorry

end

end OMA.S_mo_461467
