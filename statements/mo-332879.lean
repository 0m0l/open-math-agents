import Mathlib

/-!
# Homotopy type of transversal families of submanifolds through deformation

Source: https://mathoverflow.net/questions/332879
Asker: BrianT
settled_by: https://mathoverflow.net/questions/332879#comment830775_332879

This states the first question. Given a compact smooth real manifold M, a fixed embedded
submanifold A that is the zero set of a smooth real-valued function, and a smooth deformation
B_s through submanifolds transverse to A, are the intersections A ∩ B_s homotopy equivalent
for every pair of times?

The opening sentence uses the usual finite-dimensional smooth manifolds and embedded
submanifolds, with Hausdorff, second-countable topology and without boundary. The first
bullet of the edit specifies s ∈ [0,1], which carries its smooth manifold-with-boundary
structure. The first comment states that A and B are assumed compact. A is already
compact as a closed subset of M. Here a smooth deformation of B means the images of a jointly smooth family
of embeddings of a fixed compact parameter manifold B, as in the opening sentence about
submanifolds being deformed smoothly. A smooth compact family described by local smooth
trivializations also admits such a parametrization over an interval.

In the first question, transversality is between the submanifolds themselves. At a common
point, the two tangent images must span the ambient tangent space. The defining function
of A is only required to have A as its zero set. Intersection types carry their subspace
topologies, and independence of homotopy type is expressed by existence of homotopy
equivalences between all pairs of fibers.

Numerical controls on the unit sphere used A = {z = 0}, defined by f(x,y,z) = z³.
For B_s given by x cos θ + z sin θ = c, the intersection on A reduces to
x cos θ = c on the unit circle. At θ = 0, π/8, π/4 and c = 0, the counts were 2, 2, 2
with transverse crossings. At θ = 3π/8, 7π/16, π/2 and c = 1/2, all three
intersections were empty. With c = 1/2 at θ = 0, π/3, π/2, the counts were
2, 1, 0, and transversality failed at the middle time.

Not stated here: the second question varies the zero set and fixes B. The edit also
discusses the special case of a family of regular levels and asks about extending the
second construction to an ambient isotopy.
-/

namespace OMA.S_mo_332879

open scoped Manifold ContDiff

universe u v w

variable {m a b : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
variable {A : Type v} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin a)) A]
variable {B : Type w} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin b)) B]

def SmoothEmbedding {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] (e : N → M) : Prop :=
  Topology.IsEmbedding e ∧ ContMDiff (𝓡 n) (𝓡 m) ∞ e ∧
    ∀ x, Function.Injective (mfderiv (𝓡 n) (𝓡 m) e x)

def Transverse (i : A → M) (j : B → M) : Prop :=
  ∀ x y, i x = j y →
    (mfderiv (𝓡 a) (𝓡 m) i x).range ⊔ (mfderiv (𝓡 b) (𝓡 m) j y).range = ⊤

def Intersection (f : M → ℝ) (j : B → M) : Set M :=
  f ⁻¹' {0} ∩ Set.range j

theorem main :
    ∀ [T2Space M] [SecondCountableTopology M] [CompactSpace M] [IsManifold (𝓡 m) ∞ M]
    [T2Space A] [SecondCountableTopology A] [IsManifold (𝓡 a) ∞ A]
    [T2Space B] [SecondCountableTopology B] [CompactSpace B] [IsManifold (𝓡 b) ∞ B]
    (f : M → ℝ) (hf : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ f)
    (i : A → M) (hi : SmoothEmbedding (n := a) (m := m) i) (hA : Set.range i = f ⁻¹' {0})
    (j : Set.Icc (0 : ℝ) 1 × B → M)
    (hj : ContMDiff ((𝓡∂ 1).prod (𝓡 b)) (𝓡 m) ∞ j)
    (hB : ∀ s, SmoothEmbedding (n := b) (m := m) (fun y ↦ j (s, y)))
    (htrans : ∀ s, Transverse (a := a) (b := b) (m := m) i (fun y ↦ j (s, y))),
    ∀ s t : Set.Icc (0 : ℝ) 1,
      Nonempty (ContinuousMap.HomotopyEquiv
        (Intersection f (fun y ↦ j (s, y))) (Intersection f (fun y ↦ j (t, y)))) := by
  sorry

end OMA.S_mo_332879
