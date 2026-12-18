import Mathlib

/-!
# Euclidean-motion classes of smooth isometric embeddings

Source: https://mathoverflow.net/questions/427117

This classifies all smooth isometric embeddings of the given Riemannian manifold
into a fixed Euclidean dimension, modulo target Euclidean motions. The derivative
condition uses the given Riemannian metric on the tangent bundle. The topology
condition is expressed through squared chord lengths and also applies to noncompact
manifolds.

The parameter is a normalized scalar kernel. Its finite factorization is certified
using at most n sections of the kernel and a single constant linear map. Smoothness
and metric compatibility are tested on the finite vector of sections. The theorem
recovers an actual smooth isometric embedding from these tests and proves that two
such embeddings give the same parameter exactly when related by a Euclidean motion.
-/

namespace OMA.S_mo_427117

open scoped Manifold ContDiff Topology

section InnerProducts

variable {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def centeredGram (b : X) (f : X → V) (x y : X) : ℝ :=
  inner ℝ (f x - f b) (f y - f b)

def sections {m : ℕ} (K : X → X → ℝ) (a : Fin m → X) (x : X) : Fin m → ℝ :=
  fun i => K (a i) x

end InnerProducts

section Topology

variable {X : Type*} [TopologicalSpace X]

def chordSq (K : X → X → ℝ) (x y : X) : ℝ :=
  K x x + K y y - 2 * K x y

def HasKernelTopology (K : X → X → ℝ) : Prop :=
  (∀ x y, chordSq K x y = 0 → x = y) ∧
  ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
    ∃ r : ℝ, 0 < r ∧ ∀ y, chordSq K x y < r ^ 2 → y ∈ U

end Topology

section Manifold

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (g : Bundle.ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

def IsSmoothIsometricEmbedding (F : M → V) : Prop :=
  ContMDiff I 𝓘(ℝ, V) ∞ F ∧ Topology.IsEmbedding F ∧
    ∀ (x : M) (u v : TangentSpace I x),
      @inner ℝ V _ (mfderiv I 𝓘(ℝ, V) F x u) (mfderiv I 𝓘(ℝ, V) F x v) = g.inner x u v

def IsNashKernel (b : M) (K : M → M → ℝ) : Prop :=
  (∀ x, K b x = 0) ∧ HasKernelTopology K ∧
  ∃ (m : ℕ) (a : Fin m → M) (L : (Fin m → ℝ) →L[ℝ] V),
    m ≤ Module.finrank ℝ V ∧
    (∀ x y, K x y = inner ℝ (L (sections K a x)) (L (sections K a y))) ∧
    ContMDiff I 𝓘(ℝ, Fin m → ℝ) ∞ (sections K a) ∧
    ∀ (x : M) (u v : TangentSpace I x),
      inner ℝ (L (mfderiv I 𝓘(ℝ, Fin m → ℝ) (sections K a) x u))
        (L (mfderiv I 𝓘(ℝ, Fin m → ℝ) (sections K a) x v)) = g.inner x u v

theorem main : ∀ (n : ℕ) (b : M),
    (∀ K : M → M → ℝ, IsNashKernel (V := EuclideanSpace ℝ (Fin n)) I g b K ↔
      ∃ F : M → EuclideanSpace ℝ (Fin n),
        IsSmoothIsometricEmbedding I g F ∧ centeredGram b F = K) ∧
    (∀ F G : M → EuclideanSpace ℝ (Fin n), centeredGram b F = centeredGram b G ↔
      ∃ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
        (t : EuclideanSpace ℝ (Fin n)), ∀ x, G x = Q (F x) + t) := by
  sorry

end Manifold

end OMA.S_mo_427117
