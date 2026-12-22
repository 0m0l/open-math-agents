import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.Submersion

/-!
# Is the increasing union of disk bundles a disk bundle?

Source: https://mathoverflow.net/questions/251228
Credit: @chenyangsu

Let B be a C^r n-manifold (r >= 1) and M a closed k-dimensional C^r submanifold
of B (modeled as a C^r k-manifold embedded in B with closed image). Assume p : B -> M
is a C^r retraction and submersion, and U_0 <= U_1 <= U_2 <= ... is an increasing
sequence of open neighborhoods of M exhausting B such that:
1. each restriction p|_{U_i} : U_i -> M is a C^r fiber bundle with fiber D^{n-k},
   the open unit ball of radius 1 centered at the origin in R^{n-k};
2. for all i, j, there is a fiber-preserving C^r diffeomorphism h_{ij} : U_i -> U_j.

The question asks whether p : B -> M is also a C^r fiber bundle with fiber D^{n-k},
and whether for every i there exists a fiber-preserving C^r diffeomorphism h_i : U_i -> B.
Here r ranges over ENat with 1 <= r (covering C^1, C^2, ..., and C^infty).
-/

open Set
open scoped ContDiff Manifold

namespace OMA.S_mo_251228

/-- Euclidean model space R^d. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The open ball of radius 1 centered at the origin in R^d, as an open submanifold of R^d. -/
def openDisk (d : ℕ) : TopologicalSpace.Opens (Euc d) :=
  ⟨Metric.ball (0 : Euc d) 1, Metric.isOpen_ball⟩

/-- A map `q : E → M` between C^r manifolds is a C^r fiber bundle with fiber D^{n-k}
if `q` is C^r and every point of `M` has an open neighborhood `V` over which `q⁻¹(V)`
is fiber-preservingly C^r-diffeomorphic to `V × D^{n-k}`. -/
def IsCrDiskBundle {n k : ℕ} (r : ℕ∞ω)
    {E M : Type*} [TopologicalSpace E] [ChartedSpace (Euc n) E]
    [TopologicalSpace M] [ChartedSpace (Euc k) M]
    (q : E → M) : Prop :=
  ∃ hq : ContMDiff 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc k) r q,
    ∀ m : M, ∃ (V : TopologicalSpace.Opens M), m ∈ V ∧
      ∃ Φ : Diffeomorph 𝓘(ℝ, Euc n) (𝓘(ℝ, Euc k).prod 𝓘(ℝ, Euc (n - k)))
        (⟨q ⁻¹' (V : Set M), V.isOpen.preimage hq.continuous⟩ : TopologicalSpace.Opens E)
        (V × openDisk (n - k)) r,
        ∀ x, ((Φ x).1 : M) = q (x : E)

/-- Existence of a fiber-preserving C^r diffeomorphism between two C^r manifolds over `M`. -/
def ExistsFiberPreservingDiffeomorph {n : ℕ} (r : ℕ∞ω)
    {E₁ E₂ M : Type*} [TopologicalSpace E₁] [ChartedSpace (Euc n) E₁]
    [TopologicalSpace E₂] [ChartedSpace (Euc n) E₂]
    (p₁ : E₁ → M) (p₂ : E₂ → M) : Prop :=
  ∃ h : Diffeomorph 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) E₁ E₂ r, ∀ x : E₁, p₂ (h x) = p₁ x

theorem main :
    ∀ (n k : ℕ) (_ : k ≤ n) (r : ℕ∞) (_ : 1 ≤ r)
      (B M : Type)
      [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
      [ChartedSpace (Euc n) B] [IsManifold 𝓘(ℝ, Euc n) (r : ℕ∞ω) B]
      [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (Euc k) M] [IsManifold 𝓘(ℝ, Euc k) (r : ℕ∞ω) M]
      (ι : M → B) (p : B → M) (U : ℕ → TopologicalSpace.Opens B),
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Euc k) 𝓘(ℝ, Euc n) (r : ℕ∞ω) ι →
      IsClosed (Set.range ι) →
      (∀ m : M, p (ι m) = m) →
      Manifold.IsSubmersion 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc k) (r : ℕ∞ω) p →
      Set.range ι ⊆ (U 0 : Set B) →
      Monotone U →
      (⋃ i : ℕ, (U i : Set B)) = Set.univ →
      (∀ i : ℕ, IsCrDiskBundle (n := n) (k := k) (r : ℕ∞ω) (fun x : U i => p x.1)) →
      (∀ i j : ℕ, ExistsFiberPreservingDiffeomorph (n := n) (r : ℕ∞ω)
        (fun x : U i => p x.1) (fun x : U j => p x.1)) →
      IsCrDiskBundle (n := n) (k := k) (r : ℕ∞ω) p ∧
        ∀ i : ℕ, ExistsFiberPreservingDiffeomorph (n := n) (r : ℕ∞ω)
          (fun x : U i => p x.1) p := by
  sorry

end OMA.S_mo_251228
