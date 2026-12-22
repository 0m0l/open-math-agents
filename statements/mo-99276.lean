import Mathlib

open Bundle Manifold
open scoped ContDiff ENNReal NNReal

namespace OMA.S_mo_99276

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Sphere (n : ℕ) := Metric.sphere (0 : E (n + 1)) 1

noncomputable def north (n : ℕ) : Sphere n :=
  ⟨EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ), by
    simp⟩

/-- A self-map has Lipschitz constant at least 10000 if every smaller
nonnegative constant fails for some pair of points. -/
def HasLargeLipschitzConstant {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E d) M] [IsManifold 𝓘(ℝ, E d) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E d) ∞ (E d) (fun x : M => TangentSpace 𝓘(ℝ, E d) x))
    (f : M → M) : Prop :=
  letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E d) x) :=
    ⟨g.toRiemannianMetric⟩
  ∀ L : ℝ≥0, L < 10000 → ∃ x y : M,
    (L : ℝ≥0∞) * riemannianEDist 𝓘(ℝ, E d) x y <
      riemannianEDist 𝓘(ℝ, E d) (f x) (f y)

/-- MathOverflow 99276. For each positive n, can a compact smooth manifold
carry an n-sphere family based at the identity such that every homotopic
family has a slice with Lipschitz constant at least 10000 in every
Riemannian metric? The homotopy is between the maps on the product. -/
theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ (d : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
        (_ : SecondCountableTopology M) (_ : CompactSpace M)
        (_ : ChartedSpace (E d) M) (_ : IsManifold 𝓘(ℝ, E d) ∞ M),
        ∃ h : C(Sphere n × M, M),
          (∀ x : M, h (north n, x) = x) ∧
          ∀ (g : ContMDiffRiemannianMetric 𝓘(ℝ, E d) ∞ (E d)
            (fun x : M => TangentSpace 𝓘(ℝ, E d) x)) (h' : C(Sphere n × M, M)),
            h.Homotopic h' →
            ∃ z : Sphere n, HasLargeLipschitzConstant g (fun x => h' (z, x)) := by
  sorry

end OMA.S_mo_99276
