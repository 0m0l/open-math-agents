import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# A linear dimension bound for connectivity of spaces of smooth embeddings

Saal Hardali, MathOverflow 300802
https://mathoverflow.net/questions/300802

This states the question of whether f(n, k) has a uniform linear upper bound in n and k
for compact connected smooth n-manifolds without boundary. The natural-number index K
represents k + 1, so K = 0 asks only for existence of an embedding.

The embedding space has the C∞ topology. In local charts, continuity of a family is
expressed by joint continuity of all derivatives in the manifold variable. For each
j ≤ k the sphere extension criterion tests whether every j-sphere of embeddings
extends over its closed ball.

Formalized by Codex for Alienchisel.
-/

open scoped ContDiff Manifold

namespace OMA.S_mo_300802

universe u

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev ParameterSphere (j : ℕ) := Metric.sphere (0 : Euclidean (j + 1)) 1

abbrev ParameterBall (j : ℕ) := Metric.closedBall (0 : Euclidean (j + 1)) 1

def sphereInBall {j : ℕ} (a : ParameterSphere j) : ParameterBall j :=
  ⟨a.1, Metric.mem_closedBall.2 (Metric.mem_sphere.1 a.2).le⟩

variable {n r : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euclidean n) M]

/-- A smooth immersion that is a topological embedding. -/
def IsSmoothEmbedding (f : M → Euclidean r) : Prop :=
  ContMDiff (𝓡 n) (𝓡 r) ∞ f ∧ Topology.IsEmbedding f ∧
    ∀ x : M, Function.Injective (mfderiv (𝓡 n) (𝓡 r) f x)

/-- Each derivative of the coordinate expression varies continuously with both variables. -/
def IsContinuousSmoothFamily {P : Type*} [TopologicalSpace P]
    (F : P → M → Euclidean r) : Prop :=
  ∀ (x : M) (m : ℕ),
    ContinuousOn
      (fun z : P × Euclidean n ↦
        iteratedFDeriv ℝ m (fun y ↦ F z.1 ((chartAt (Euclidean n) x).symm y)) z.2)
      (Set.prod Set.univ (chartAt (Euclidean n) x).target)

def EmbeddingSphereExtends (n r j : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Euclidean n) M] : Prop :=
  ∀ F : ParameterSphere j → M → Euclidean r,
    IsContinuousSmoothFamily (n := n) F → (∀ a, IsSmoothEmbedding (n := n) (F a)) →
      ∃ G : ParameterBall j → M → Euclidean r,
        IsContinuousSmoothFamily (n := n) G ∧ (∀ b, IsSmoothEmbedding (n := n) (G b)) ∧
        ∀ a : ParameterSphere j, G (sphereInBall a) = F a

def DimensionWorks (n r K : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Euclidean n) M] [IsManifold (𝓡 n) ∞ M],
      (∃ f : M → Euclidean r, IsSmoothEmbedding (n := n) f) ∧
      ∀ j < K, EmbeddingSphereExtends n r j M

theorem main : ∃ A B C : ℕ,
    ∀ n K : ℕ, ∃ r ≤ A * n + B * K + C, DimensionWorks.{u} n r K := by
  sorry

end OMA.S_mo_300802
